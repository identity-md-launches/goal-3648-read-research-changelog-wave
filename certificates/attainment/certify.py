#!/usr/bin/env python3
"""Generate deterministic exact witness certificates from candidate parameters."""

import json
from math import comb
from pathlib import Path

from clipped_risk import risk_record
from gas_model import gas_record
from pors_geometry import ceil_div, chooser, subset_histogram
from wots_digitsum import nu

CANDIDATES = {
    16: (14, 1, 9, 17, 5, 56, 160, 118),
    20: (26, 2, 9, 14, 6, 50, 180, 92),
}
PARAM_NAMES = ("h", "d", "k", "a", "w", "l", "S", "m")
RISK_TRUNCATIONS = {16: (96, 8), 20: (32, 0)}


def build_witness(p, params, digit_count_fn, count_factory):
    h, d, k, a, w, length, target, m = params
    if not (
        d > 0 and h > 0 and h % d == 0 and k > 0 and a > 0
        and w >= 2 and length > 0 and w**length >= 2**128
        and 0 <= target <= (w - 1) * length
    ):
        raise ValueError("candidate outside full-word domain")

    space = w**length
    digit_count = digit_count_fn(w, length, target)
    if not 0 < digit_count <= space:
        raise ValueError("invalid digit-sum count")
    digit_attempts = ceil_div(space, digit_count)
    leaves = k * 2**a
    subset_total = comb(leaves, k)
    tree_height = (leaves - 1).bit_length()
    stride = k * tree_height + 1
    base = 1 << (((2 * leaves)**k + 1).bit_length())
    count = count_factory(leaves, k, stride, base)
    selection = chooser(params, digit_attempts, subset_total, count)
    if selection["selected_m"] != m:
        raise ValueError(f"p={p}: chooser returned {selection['selected_m']}, candidate m={m}")

    size = 32 + 4 * d + 16 * (h + d * length + k + m)
    hashes = 1 + k + m + d * ((w - 1) * length - target + 2) + h
    octopus_attempts = selection["rows"][-1]["attempts"]
    signing = selection["hyper_hashes"] + selection["pors_fixed_hashes"] + 2 * octopus_attempts
    gas = gas_record(size, hashes, m, leaves)
    return {
        "p": p, "params": dict(zip(PARAM_NAMES, params)), "u": h // d,
        "tuple": [size, hashes, gas["headline"], signing, 2**p],
        "gas": gas,
        "wots": {
            "space": space, "count": digit_count, "attempts": digit_attempts,
            "packing_base": 1 << (space + 1).bit_length(),
        },
        "octopus": {
            "leaves": leaves, "tree_height": tree_height, "subset_total": subset_total,
            "packing_stride": stride, "packing_base": base,
        },
        "chooser": selection,
        "risk": risk_record(p, h, k, a, *RISK_TRUNCATIONS[p]),
    }


def histogram_counts(leaves, k, stride, base):
    histogram = subset_histogram(leaves, k)
    if sum(histogram.values()) != comb(leaves, k):
        raise ValueError("subset histogram has incorrect mass")
    return lambda m: sum(count for nodes, count in histogram.items() if nodes <= m)


def main():
    data = {
        "schema": "pors-attainment-v1",
        "witnesses": [build_witness(p, params, nu, histogram_counts) for p, params in CANDIDATES.items()],
    }
    Path(__file__).with_name("witnesses.json").write_text(json.dumps(data, indent=2) + "\n")


if __name__ == "__main__":
    main()
