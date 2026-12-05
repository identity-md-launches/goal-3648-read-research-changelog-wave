#!/usr/bin/env python3
"""Check every covering inequality and terminal interval in the proof data.

This does not call the generator or trust its counts. It reconstructs the
finite domain, verifies the risk certificates, and rejects any uncovered case.
It uses explicit checks (also active under python -O).
"""

import argparse
from collections import Counter
from functools import cache
import hashlib
import json
from pathlib import Path

from model import (
    CAPACITY, HASH_CAP, MODEL, PRECISION, SIGN_CAP, TARGETS, UNIT,
    compositions, derive_bounds, dominates, gas, metrics, risk_interval,
)

HERE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_hex(value):
    require(isinstance(value, str), "risk/count integer must be a hexadecimal string")
    integer = int(value, 16)
    require(value == hex(integer) and integer >= 0, "noncanonical nonnegative integer")
    return integer


@cache
def hash_limit(strict, size):
    # Linear scan, independent of the generator's binary inversion.
    possible = [h for h in range(HASH_CAP + 1) if gas(size, h) < strict]
    return possible[-1] if possible else -1


@cache
def digit_counts(w, length, end):
    """Independent polynomial multiplication, truncated only above end."""
    row = [1] + [0] * end
    for _ in range(length):
        new = []
        window = 0
        for e in range(end + 1):
            window += row[e]
            if e >= w:
                window -= row[e - w]
            new.append(window)
        row = new
    return tuple(row)


def check_terminal(record, shape, q, strict, bounds, stats):
    require(record["shape"] == shape["shape"], "terminal shape changed")
    require(record["length_max"] == shape["length_max"], "terminal length coverage changed")
    require(record["z_max"] == shape["z_max"], "terminal z coverage changed")
    d, u, k, a = shape["shape"]
    h, f = d * u, (k - 1) * (a + 1)
    low, high = map(read_hex, record["risk_interval"])
    require((low, high) == risk_interval(q, h, k - 1, a), "terminal risk interval mismatch")
    z = record["z_min"]
    require(a <= z <= shape["z_max"], "z minimum outside permitted interval")
    require(high * CAPACITY <= UNIT << z, "z minimum not proved secure")
    require(z == a or low * CAPACITY > UNIT << (z - 1), "smaller z not excluded")
    expected_lengths = [(l, w) for l, w in bounds["lengths"] if l <= shape["length_max"]]
    require([r[0] for r in record["lengths"]] == [l for l, w in expected_lengths],
            "missing, duplicated, reordered, or extra terminal length")
    candidates = []
    fixed = (k - 1) * (3 * (1 << a) - 1) + 1
    for plan, (length, first_w) in zip(record["lengths"], expected_lengths):
        require(len(plan) == 5, "bad length record")
        _, deficit, stop_w, reason, checked = plan
        size = 32 + 4 * d + 16 * (h + f + d * length)
        wanted = (hash_limit(strict, size) - 2 - h - f) // d - 2
        require(deficit == wanted, "incorrect strict gas/raw hash deficit bound")
        require(first_w <= stop_w <= SIGN_CAP + 1, "invalid radix-tail start")
        stats["terminal_lengths"] += 1
        stats["tail_" + reason] += 1
        stats["exact_radices"] += len(checked)
        stats["exact_deficits"] += sum(r[1] + 1 for r in checked)
        if reason == "gas":
            require(deficit < 0 and stop_w == first_w and checked == [], "invalid gas tail")
            continue
        require(deficit >= 0, "negative deficit without gas rejection")
        require([r[0] for r in checked] == list(range(first_w, stop_w)),
                "missing or duplicate radix before tail")

        def attempts(w):
            tree = d * ((1 << u) * (length * w + 2) - 1)
            return (SIGN_CAP - fixed - tree - 2 * (1 << z)) // d

        for w, end, argmax, largest_hex in checked:
            permitted = attempts(w)
            require(permitted >= 1 and w**length <= permitted * compositions(deficit, length),
                    "radix should have been an earlier monotone tail")
            require(end == min(deficit, length * (w - 1)), "incomplete deficit interval")
            counts = digit_counts(w, length, end)
            largest = max(counts)
            require(read_hex(largest_hex) == largest and argmax == counts.index(largest),
                    "digit-count certificate disagrees with polynomial multiplication")
            for e, nu in enumerate(counts):
                if w**length <= permitted * nu:
                    params = [h, d, k, a, z, w, length, (w - 1) * length - e]
                    candidates.append({"parameters": params, "tuple": metrics(q, *params)})
        permitted = attempts(stop_w)
        if reason == "signing":
            require(permitted < 1, "unproved signing tail")
        elif reason == "composition":
            require(permitted >= 1 and stop_w**length > permitted * compositions(deficit, length),
                    "unproved composition tail")
        else:
            raise ValueError("unknown terminal reason")
    return candidates


def verify(certificate):
    c = certificate
    logq = c["logq"]
    require(logq in TARGETS, "unexpected query budget")
    q, strict = 1 << logq, TARGETS[logq]
    for key, value in {
        "format": "fors-exclusion-v1", "model": MODEL, "q_s": q,
        "strict_gas": strict, "signing_cap": SIGN_CAP, "raw_hash_cap": HASH_CAP,
        "risk_precision_bits": PRECISION,
    }.items():
        require(c[key] == value, f"incorrect {key}")
    bounds = derive_bounds(strict)
    require(c["bounds"] == bounds, "incorrect finite bounds/lengths/pairs")
    # Independently validate the endpoints used to cover all integer radices.
    for length, w in bounds["lengths"]:
        require((w - 1)**length < CAPACITY <= w**length, "invalid least radix")
    exponent = bounds["height_max"] + bounds["a_z_max"]
    require(c["k1_risk_lower_exponent"] == exponent < 128, "k=1 not excluded")
    # Validate each numerical lower bound before using any dominance box.
    corners = []
    for row in c["risk_corners"]:
        require(len(row) == 5, "bad risk-corner record")
        h, m, a, z, encoded_lower = row
        require(1 <= h <= bounds["height_max"] and 1 <= m < bounds["k_max"]
                and 1 <= a <= z <= 22, "risk corner outside bounded domain")
        low = read_hex(encoded_lower)
        require(low == risk_interval(q, h, m, a)[0], "risk-corner lower bound mismatch")
        require(low * CAPACITY > UNIT << z, "risk corner is not strictly insecure")
        corners.append(tuple(row[:4]))
    require(len(set(corners)) == len(corners), "duplicate risk corner")
    terminals = {tuple(t["shape"]): t for t in c["terminals"]}
    require(len(terminals) == len(c["terminals"]), "duplicate terminal shape")
    used = set()
    stats = Counter()
    min_l, min_lw = bounds["min_length"], bounds["min_length_times_radix"]
    candidates = []

    # This traversal does not invoke generate.cost_shapes or risk_cover.
    # Reconstruct (d,u) from the ORIGINAL finite rectangle, checking omissions.
    eligible_pairs = []
    for d in range(1, bounds["d_max"] + 1):
        for u in range(1, bounds["u_max"] + 1):
            h = d * u
            least_tree = d * ((1 << u) * (min_lw + 2) - 1)
            if 32 + 4 * d + 16 * d * (u + min_l) > bounds["bytes_max"]:
                continue
            if least_tree + d + 5 > SIGN_CAP:
                continue
            eligible_pairs.append([d, u])
            room = (bounds["bytes_max"] - 32 - 4 * d) // 16 - h
            # Use the coarse global k,a rectangle, not the generator's limits.
            for k in range(2, bounds["k_max"] + 1):
                for a in range(1, 23):
                    f = (k - 1) * (a + 1)
                    if f + d * min_l > room:
                        continue
                    stats["byte_shapes"] += 1
                    length_max = (room - f) // d
                    fixed = (k - 1) * (3 * (1 << a) - 1) + 1
                    free = SIGN_CAP - fixed - least_tree - d
                    if free < 2 * (1 << a):
                        stats["fixed_signing_reject"] += 1
                        continue
                    # Check the exponent endpoint without trusting bit_length.
                    zs = [z for z in range(a, 23) if 2 * (1 << z) <= free]
                    zmax = zs[-1]
                    least_size = 32 + 4 * d + 16 * (h + f + d * min_l)
                    vmax = (hash_limit(strict, least_size) - 2 - h - f) // d - 2
                    if vmax < 0:
                        stats["gas_reject"] += 1
                        continue
                    attempts = (SIGN_CAP - fixed - least_tree - 2 * (1 << a)) // d
                    if attempts * compositions(vmax, length_max) < CAPACITY:
                        stats["composition_reject"] += 1
                        continue
                    stats["risk_input_shapes"] += 1
                    p = (h, k - 1, a, zmax)
                    if any(dominates(corner, p) for corner in corners):
                        stats["risk_dominance_reject"] += 1
                        continue
                    key = (d, u, k, a)
                    require(key in terminals, f"uncovered cost shape {key}")
                    row = {"shape": list(key), "z_max": zmax, "length_max": length_max}
                    candidates.extend(check_terminal(terminals[key], row, q, strict, bounds, stats))
                    used.add(key)
    require(eligible_pairs == bounds["pairs"], "pair coverage disagrees")
    require(used == set(terminals), "unused/extra terminal shapes")
    stats["terminal_shapes"] = len(used)
    stats["risk_corners"] = len(corners)
    stats["counterexamples"] = len(candidates)
    require(c["counterexamples"] == candidates, "counterexample list mismatch")
    require(c["counts"] == dict(sorted(stats.items())), "enumeration counts mismatch")
    return {"q_s": q, "strict_gas": strict, "excluded": not candidates,
            "checks_passed": [
                "strict integer objective and finite bounds",
                "full-capacity length/radix endpoints",
                "analytic k=1 risk bound",
                f"{len(corners)} directed risk-corner inequalities",
                "coverage of every finite cost shape",
                f"{len(used)} terminal least-secure-z intervals",
                f"{stats['terminal_lengths']} length/radix tail inequalities",
                "exact terminal, counterexample, and count agreement",
            ], "counts": dict(sorted(stats.items())),
            "exact_digit_cases_checked": stats["exact_radices"],
            "not_checked": ["Lean proofs", "six proof kernels", "cryptographic security reduction",
                            "literal Sage execution or measured EVM gas"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", type=Path, nargs="*")
    parser.add_argument("--record", type=Path)
    args = parser.parse_args()
    records = []
    for path in args.paths or [HERE / "data" / "q16.json", HERE / "data" / "q20.json"]:
        raw = path.read_bytes()
        result = verify(json.loads(raw))
        result["certificate_sha256"] = hashlib.sha256(raw).hexdigest()
        result["certificate"] = path.name
        records.append(result)
        print(json.dumps(result, sort_keys=True), flush=True)
    if args.record:
        args.record.write_text(json.dumps({"replays": records}, indent=2) + "\n", encoding="utf-8")
    if not all(r["excluded"] for r in records):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
