"""Track headline gas and the separate pinned Sage calibration."""


def round_half_even(numerator, denominator):
    quotient, remainder = divmod(numerator, denominator)
    if 2 * remainder > denominator or (2 * remainder == denominator and quotient % 2):
        return quotient + 1
    return quotient


def gas_record(size, hashes, cutoff, leaves):
    compute = 16 * size + round_half_even(36_117_580 + 194_204 * hashes, 1000)
    calldata = 40 * size
    ops = hashes + cutoff + 5 * (leaves - 1).bit_length() + 26
    calibrated_execution = round_half_even(
        3_611_758_115_183_245_000 + 19_420_418_848_167_540 * ops, 10**14
    )
    return {
        "compute_branch": compute,
        "calldata_branch": calldata,
        "headline": max(compute, calldata),
        "calibrated_ops": ops,
        "calibrated_execution": calibrated_execution,
        "calibrated_total": max(16 * size + calibrated_execution, calldata),
    }
