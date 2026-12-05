"""Integer subset counting and replay of the study's signing-gas chooser."""

from collections import Counter
from functools import cache


@cache
def subset_histogram(leaves, selected):
    """Counts indexed by authentication-node count for a left-filled tree."""
    if selected == 0 or leaves == 1:
        return {0: 1}
    half = 1 << ((leaves - 1).bit_length() - 1)
    # Start with a perfect tree of 2*quarter leaves, then expand its
    # leftmost leaves into pairs until the prescribed leaf count is reached.
    left = min(half, leaves - half // 2)
    right = leaves - left
    result = Counter()
    for i in range(max(0, selected - right), min(selected, left) + 1):
        j = selected - i
        for left_nodes, left_count in subset_histogram(left, i).items():
            for right_nodes, right_count in subset_histogram(right, j).items():
                nodes = left_nodes + right_nodes + int(i == 0 or j == 0)
                result[nodes] += left_count * right_count
    return dict(result)


def ceil_div(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def th(words):
    return 30 + 6 * ceil_div(28 + 16 * words, 32)


def chooser(params, digit_attempts, subset_total, count):
    h, d, k, a, w, length, _, _ = params
    u = h // d
    leaves = k << a
    hyper_hashes = d * (2**u * (length * w + 2) - 1 + digit_attempts)
    hyper_gas = 42 * hyper_hashes + (th(length) - 42) * (d << u)
    pors_fixed_hashes = 3 * leaves - 1
    pors_fixed_gas = 42 * pors_fixed_hashes
    fors_gas = 42 * (k - 1) * (3 * 2**a - 1) + th(k - 1) + 96 * 2**a
    rhs = 111 * (hyper_gas + fors_gas)
    start = (k - 1) * a - 22
    rows = []
    for step in range(20):
        cutoff = start + step
        favorable = count(cutoff)
        if favorable <= 0:
            raise ValueError(f"unsupported cutoff {cutoff}")
        attempts = ceil_div(subset_total, favorable)
        lhs = 100 * (hyper_gas + pors_fixed_gas + 96 * attempts)
        accepted = lhs < rhs
        rows.append({
            "m": cutoff, "count": favorable, "attempts": attempts,
            "lhs": lhs, "accepted": accepted,
        })
        if accepted or step == 19:
            break
    return {
        "start": start, "start_supported": rows[0]["count"] > 0,
        "hyper_hashes": hyper_hashes, "hyper_gas": hyper_gas,
        "pors_fixed_hashes": pors_fixed_hashes, "pors_fixed_gas": pors_fixed_gas,
        "fors_gas": fors_gas, "rhs": rhs, "rows": rows,
        "selected_m": cutoff, "forced_last": not accepted,
    }
