#!/usr/bin/env python3
"""Generate compact FORS+C exclusion certificates, with no external packages."""

import argparse
from collections import Counter
import json
from pathlib import Path

from model import (
    CAPACITY, HASH_CAP, MODEL, PRECISION, SIGN_CAP, TARGETS, UNIT,
    compositions, derive_bounds, digit_count, dominates, fors_work,
    maximal_points, maximum_hashes, metrics, necessary_z, risk_interval, tree_work,
)

HERE = Path(__file__).resolve().parent


def cost_shapes(strict, bounds):
    """Each skipped interval is justified by one of P1--P5 in PROOF.md."""
    stats = Counter()
    shapes = []
    min_l, min_lw = bounds["min_length"], bounds["min_length_times_radix"]
    for d, u in bounds["pairs"]:
        h = d * u
        room = (bounds["bytes_max"] - 32 - 4 * d) // 16 - h
        tree_low = d * ((1 << u) * (min_lw + 2) - 1)
        for k in range(2, (room - d * min_l) // 2 + 2):
            m = k - 1
            for a in range(1, min(22, (room - d * min_l) // m - 1) + 1):
                stats["byte_shapes"] += 1
                f = m * (a + 1)
                length_max = (room - f) // d
                fixed = fors_work(k, a)
                free = SIGN_CAP - fixed - tree_low - d
                if free < 2 * (1 << a):
                    stats["fixed_signing_reject"] += 1
                    continue
                zmax = (free // 2).bit_length() - 1
                base = 32 + 4 * d + 16 * (h + f)
                vmax = (maximum_hashes(strict, base + 16 * d * min_l) - 2 - h - f) // d - 2
                if vmax < 0:
                    stats["gas_reject"] += 1
                    continue
                attempts = (SIGN_CAP - fixed - tree_low - 2 * (1 << a)) // d
                if attempts * compositions(vmax, length_max) < CAPACITY:
                    stats["composition_reject"] += 1
                    continue
                shapes.append({"shape": [d, u, k, a], "z_max": zmax,
                               "length_max": length_max})
    stats["risk_input_shapes"] = len(shapes)
    return shapes, stats


def point(row):
    d, u, k, a = row["shape"]
    return (d * u, k - 1, a, row["z_max"])


def risk_cover(q, shapes):
    """Cover insecure boxes by dominating corners; leave all others explicit."""
    pending = {point(s) for s in shapes}
    bad = []
    while pending:
        frontier = maximal_points(pending)
        new_bad = []
        for h, m, a, z in frontier:
            lower, _ = risk_interval(q, h, m, a)
            if lower * CAPACITY > UNIT << z:
                new_bad.append((h, m, a, z))
                bad.append([h, m, a, z, hex(lower)])
        # A non-rejecting corner is removed only as a point, never as a box.
        pending.difference_update(frontier)
        pending = {p for p in pending if not any(dominates(c, p) for c in new_bad)}
    remaining = [s for s in shapes if not any(dominates(c[:4], point(s)) for c in bad)]
    return sorted(bad), remaining


def terminal(q, strict, bounds, row):
    d, u, k, a = row["shape"]
    h, f = d * u, (k - 1) * (a + 1)
    low, high = risk_interval(q, h, k - 1, a)
    z = necessary_z(low, a)
    if z > row["z_max"] or high * CAPACITY > UNIT << z:
        raise ArithmeticError(f"undecided risk interval for {row['shape']}")
    out = dict(row, z_min=z, risk_interval=[hex(low), hex(high)], lengths=[])
    candidates = []
    fixed = fors_work(k, a)
    for length, first_w in bounds["lengths"]:
        if length > row["length_max"]:
            break
        size = 32 + 4 * d + 16 * (h + f + d * length)
        deficit = (maximum_hashes(strict, size) - 2 - h - f) // d - 2
        if deficit < 0:
            out["lengths"].append([length, deficit, first_w, "gas", []])
            continue
        crude = compositions(deficit, length)
        w = first_w
        digit_checks = []
        while True:
            attempts = (SIGN_CAP - fixed - tree_work(d, u, length, w) - 2 * (1 << z)) // d
            if attempts < 1:
                reason = "signing"
                break
            if w**length > attempts * crude:
                reason = "composition"
                break
            end = min(deficit, length * (w - 1))
            counts = [digit_count(w, length, e) for e in range(end + 1)]
            largest = max(counts)
            digit_checks.append([w, end, counts.index(largest), hex(largest)])
            for e, nu in enumerate(counts):
                if w**length <= attempts * nu:
                    target = (w - 1) * length - e
                    params = [h, d, k, a, z, w, length, target]
                    candidates.append({"parameters": params, "tuple": metrics(q, *params)})
            w += 1
        out["lengths"].append([length, deficit, w, reason, digit_checks])
    return out, candidates


def generate(logq):
    q, strict = 1 << logq, TARGETS[logq]
    bounds = derive_bounds(strict)
    # k=1: P(R>=1)>=2^-h, hence risk>=2^-(h+z)>2^-128.
    if bounds["height_max"] + bounds["a_z_max"] >= 128:
        raise ArithmeticError("the analytic k=1 exclusion needs a stronger bound")
    shapes, stats = cost_shapes(strict, bounds)
    corners, remaining = risk_cover(q, shapes)
    terminals, counterexamples = [], []
    for shape in remaining:
        record, candidates = terminal(q, strict, bounds, shape)
        terminals.append(record)
        counterexamples.extend(candidates)
    stats["risk_corners"] = len(corners)
    stats["risk_dominance_reject"] = len(shapes) - len(remaining)
    stats["terminal_shapes"] = len(terminals)
    for term in terminals:
        for length, deficit, stop, reason, checked in term["lengths"]:
            stats["terminal_lengths"] += 1
            stats["tail_" + reason] += 1
            stats["exact_radices"] += len(checked)
            stats["exact_deficits"] += sum(r[1] + 1 for r in checked)
    stats["counterexamples"] = len(counterexamples)
    return {
        "format": "fors-exclusion-v1", "model": MODEL, "logq": logq, "q_s": q,
        "strict_gas": strict, "signing_cap": SIGN_CAP, "raw_hash_cap": HASH_CAP,
        "risk_precision_bits": PRECISION, "bounds": bounds,
        "k1_risk_lower_exponent": bounds["height_max"] + 22,
        "risk_corners": corners, "terminals": terminals,
        "counterexamples": counterexamples, "counts": dict(sorted(stats.items())),
    }


def encoded(certificate):
    # Each large array entry occupies one line: compact, diffable proof data.
    lines = ["{"]
    for index, key in enumerate(sorted(certificate)):
        value = certificate[key]
        suffix = "," if index + 1 < len(certificate) else ""
        if key in ("risk_corners", "terminals"):
            lines.append(f"  {json.dumps(key)}: [")
            for i, row in enumerate(value):
                lines.append("    " + json.dumps(row, sort_keys=True, separators=(",", ":"))
                             + ("," if i + 1 < len(value) else ""))
            lines.append("  ]" + suffix)
        else:
            lines.append("  " + json.dumps(key) + ": "
                         + json.dumps(value, sort_keys=True, separators=(",", ":")) + suffix)
    return ("\n".join(lines) + "\n}\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logq", type=int, choices=TARGETS, action="append")
    parser.add_argument("--output-dir", type=Path, default=HERE / "data")
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    for logq in sorted(set(args.logq or TARGETS)):
        result = generate(logq)
        path = args.output_dir / f"q{logq}.json"
        path.write_bytes(encoded(result))
        print(json.dumps({"file": str(path), "counts": result["counts"]}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
