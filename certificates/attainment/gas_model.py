"""Exact EIP-7623 gas floor model G(B, H) for SPHINCS- style verification.

G(B, H) = max( 16*B + round_half_even(36117.58115183245 + 194.2041884816754*H),
               40*B )

The two summands are reported separately as the "compute branch" and the
"calldata branch" of G, per the task's request to report both branches.

Coefficients and the round-half-to-even tie rule are taken from the pinned
`min_gas.py` cost estimator in nconsigny/EVM-SPHINCs-Parameters at commit
00d4244949b27dd5e419d988037f55918b8aa7a6 (exact affine regression of the
calibrated per-operation verifier gas, confirmed below against two published
witnesses). All arithmetic here is exact integer arithmetic: the decimal
coefficients are stored as an exact integer numerator over a power-of-ten
denominator, so there is no floating-point rounding error anywhere in the
computation of either branch.
"""

from fractions import Fraction

# 36117.58115183245 and 194.2041884816754 as exact integers over DEN.
DEN = 10 ** 14
INTERCEPT_NUM = 3_611_758_115_183_245_000   # 36117.58115183245 * DEN
PER_OP_NUM = 19_420_418_848_167_540         # 194.2041884816754 * DEN


def round_half_even(numerator: int, denominator: int) -> int:
    """Exact round-half-to-even of numerator/denominator, numerator/denominator >= 0."""
    q, r = divmod(numerator, denominator)
    twice_r = 2 * r
    if twice_r < denominator:
        return q
    if twice_r > denominator:
        return q + 1
    # exact tie: round to even
    return q if q % 2 == 0 else q + 1


def compute_branch_gas(sig_bytes: int, verifier_hashes: int) -> int:
    """16*B + round_half_even(intercept + per_op*H)."""
    compute_num = INTERCEPT_NUM + PER_OP_NUM * verifier_hashes
    compute_gas = round_half_even(compute_num, DEN)
    return 16 * sig_bytes + compute_gas


def calldata_branch_gas(sig_bytes: int) -> int:
    """40*B calldata floor branch."""
    return 40 * sig_bytes


def total_gas(sig_bytes: int, verifier_hashes: int) -> dict:
    compute_branch = compute_branch_gas(sig_bytes, verifier_hashes)
    calldata_branch = calldata_branch_gas(sig_bytes)
    return {
        "compute_branch": compute_branch,
        "calldata_branch": calldata_branch,
        "eip7623_total_gas": max(compute_branch, calldata_branch),
    }


if __name__ == "__main__":
    # Replay check against the two published witnesses this certificate targets.
    for label, B, H, expected in [
        ("q_s=2^16", 3188, 208, 127520),
        ("q_s=2^20", 3672, 272, 147693),
    ]:
        g = total_gas(B, H)
        ok = g["eip7623_total_gas"] == expected
        print(label, g, "expected", expected, "match" if ok else "MISMATCH")
