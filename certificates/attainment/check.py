#!/usr/bin/env python3
"""Offline replay of the fixed attainment candidates using packed counts."""

import json
from fractions import Fraction
from functools import cache
from pathlib import Path
import sys

from certify import CANDIDATES, build_witness

PUBLISHED = {
    16: [3188, 208, 127520, 9980271, 65536],
    20: [3672, 272, 147693, 8717353, 1048576],
}


def packed_digit_count(w, length, target):
    base = 1 << (w**length + 1).bit_length()
    digit_polynomial = sum(base**digit for digit in range(w))
    return digit_polynomial**length // base**target % base


def packed_counts(leaves, k, stride, base):
    """Replay Prior.lean's grow/pack/readCount using modular integer arithmetic."""
    block_size = base**stride
    bits = base.bit_length() - 1
    mask = (1 << (bits * stride * (k + 1))) - 1

    def join(left, right):
        return (left * right + base * (left + right)) & mask

    @cache
    def full(height):
        if height == 0:
            return block_size
        child = full(height - 1)
        return join(child, child)

    # Since leaves = k * 2**a, the lowest common perfect-subtree height
    # in PorsModel.grow is a.
    a = (leaves // k).bit_length() - 1

    def grow(height, extra):
        if extra == 0:
            return full(a + height)
        if extra >= 2**height:
            return full(a + height + 1)
        half = 2**(height - 1)
        return join(grow(height - 1, min(extra, half)), grow(height - 1, max(0, extra - half)))

    height = k.bit_length() - 1
    coefficients = grow(height, k - 2**height) // block_size**k
    return lambda m: coefficients % base**(m + 1) % (base - 1)


def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON key {key}")
        result[key] = value
    return result


def require_equal(saved, replayed, path="certificate"):
    # Compare exact types too. Python otherwise treats True, 1 and 1.0 as equal.
    if type(saved) is not type(replayed):
        raise ValueError(f"{path}: incorrect type")
    if isinstance(replayed, dict):
        if saved.keys() != replayed.keys():
            raise ValueError(f"{path}: incorrect fields")
        for key in replayed:
            require_equal(saved[key], replayed[key], f"{path}.{key}")
    elif isinstance(replayed, list):
        if len(saved) != len(replayed):
            raise ValueError(f"{path}: incorrect length")
        for index, (actual, expected) in enumerate(zip(saved, replayed)):
            require_equal(actual, expected, f"{path}[{index}]")
    elif saved != replayed:
        raise ValueError(f"{path}: replay mismatch")


def check(path):
    saved = json.loads(path.read_text(), object_pairs_hook=no_duplicates)
    witnesses = []
    for p, params in CANDIDATES.items():
        witness = build_witness(p, params, packed_digit_count, packed_counts)
        _, hashes, _, signing, _ = witness["tuple"]
        if hashes > 450 or signing > 10_000_000:
            raise ValueError(f"p={p}: benchmark cap exceeded")
        if Fraction(*witness["risk"]["upper"]) > Fraction(1, 2**128):
            raise ValueError(f"p={p}: risk bound exceeds 2^-128")
        if witness["chooser"]["forced_last"]:
            raise ValueError(f"p={p}: forced return does not prove first acceptance")
        if witness["tuple"] != PUBLISHED[p]:
            raise ValueError(f"p={p}: published tuple disagrees with replay {witness['tuple']}")
        witnesses.append(witness)

    require_equal(saved, {"schema": "pors-attainment-v1", "witnesses": witnesses})
    for witness in witnesses:
        p, selection = witness["p"], witness["chooser"]
        rejected = len(selection["rows"]) - 1
        print(f"p={p}: {tuple(witness['tuple'])}; "
              f"m={selection['selected_m']} after {rejected} rejections; "
              "both caps and risk <= 2^-128 verified")


def main():
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("witnesses.json")
    try:
        check(path)
    except (OSError, ValueError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
