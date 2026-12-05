"""WOTS+C constant-digit-sum encoding count nu(w, l, S) and the exact expected
grinding (resampling) cost it implies, for the W+C_P+FP (WOTS+C with PORS+FP)
variant described in nconsigny/EVM-SPHINCs-Parameters@00d4244 `costs.sage`
(`compute_nu`) and in the leanXMSS-style constant-weight-code literature cited
on the track's README (`IsGenCodeword`, `GenWord`).

A WOTS+C message encoding is a length-l vector of base-w digits whose sum
equals the fixed target S_wn. nu(w, l, S) counts exactly how many of the w^l
possible digit vectors hit that target, via inclusion-exclusion over which
digits are forced to be >= w:

    nu(w, l, S) = sum_{j=0}^{l} (-1)^j * C(l, j) * C((S + l) - j*w - 1, l-1)

with the convention that C(n, l-1) = 0 whenever n < l-1 (the term is
combinatorially vacuous, not merely numerically zero) -- this matches the
"sets the binomial term to 0 when n < l-1" behaviour of `compute_nu`.

All arithmetic is exact Python integer arithmetic (arbitrary precision); no
term is ever approximated.
"""

import math


def nu(w: int, l: int, S: int) -> int:
    total = 0
    for j in range(l + 1):
        n = (S + l) - j * w - 1
        k = l - 1
        term = 0 if (n < k or n < 0) else math.comb(l, j) * math.comb(n, k)
        total += (-1 if j % 2 else 1) * term
    return total


def expected_grinding_attempts_per_layer(w: int, l: int, S: int) -> int:
    """Exact ceil(w^l / nu(w,l,S)): expected resamples to hit the target sum
    once per WOTS+C key-pair layer, per `compute_nu`'s documented
    `d * ceil(w^l / nu)` expected search cost (the per-layer factor here;
    the caller multiplies by d for the full hypertree)."""
    n = nu(w, l, S)
    if n <= 0:
        raise ValueError(f"nu(w={w}, l={l}, S={S}) = {n} <= 0: target sum unreachable or miscomputed")
    space = w ** l
    return -(-space // n)  # exact ceiling division on Python ints


def success_probability(w: int, l: int, S: int):
    """Exact per-trial success probability nu/w^l as a Fraction, in lowest terms."""
    from fractions import Fraction
    return Fraction(nu(w, l, S), w ** l)


if __name__ == "__main__":
    for label, w, l, S in [("q_s=2^16", 5, 56, 160), ("q_s=2^20", 6, 50, 180)]:
        n = nu(w, l, S)
        space = w ** l
        attempts = expected_grinding_attempts_per_layer(w, l, S)
        print(label, f"nu={n} (bits={n.bit_length()})",
              f"w^l bits={space.bit_length()}",
              f"expected_attempts_per_layer={attempts}")
