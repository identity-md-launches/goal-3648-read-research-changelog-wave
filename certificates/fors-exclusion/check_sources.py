#!/usr/bin/env python3
"""Optional pinned-source correspondence check, separate from offline replay.

This is NOT a Sage run. Selected source function ASTs are evaluated in Python
with rational division, explicit full-capacity l, and exact decimal calibration
constants. The source z=a signer is extended by the stated grinding delta.
Only definitions from SHA256-checked public sources are evaluated.
"""

import argparse
import ast
from fractions import Fraction
import hashlib
import json
from math import ceil, comb
from pathlib import Path
import urllib.request

from model import execution_gas, metrics, risk_interval, UNIT
from replay import require

HERE = Path(__file__).resolve().parent


class RationalDivision(ast.NodeTransformer):
    def visit_BinOp(self, node):
        self.generic_visit(node)
        if isinstance(node.op, ast.Div):
            return ast.copy_location(ast.Call(func=ast.Name(id="_ratio", ctx=ast.Load()),
                                              args=[node.left, node.right], keywords=[]), node)
        return node


def selected_functions(source, names, namespace):
    tree = ast.parse(source)
    nodes = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name in names]
    require({n.name for n in nodes} == set(names), "missing selected source function")
    module = ast.Module(body=nodes, type_ignores=[])
    module = ast.fix_missing_locations(RationalDivision().visit(module))
    exec(compile(module, "<pinned selected source definitions>", "exec"), namespace)


def check(directory, download=False):
    manifest = json.loads((HERE / "sources.json").read_text())
    for name, metadata in manifest.items():
        path = directory / name
        if download:
            path.parent.mkdir(parents=True, exist_ok=True)
            with urllib.request.urlopen(metadata["url"], timeout=30) as response:
                path.write_bytes(response.read())
        require(hashlib.sha256(path.read_bytes()).hexdigest() == metadata["sha256"],
                f"source SHA256 mismatch: {name}")
    source = (directory / "costs.sage").read_text()
    ns = {"_ratio": lambda a, b: Fraction(a) / Fraction(b), "ceil": ceil,
          "binomial": comb, "F": Fraction, "DEFAULT_CALLDATA_MODEL": "7623"}
    constant_names = {
        "hashbytes", "counter_size", "randomness_size", "tweak_size", "msg_size",
        "GAS_KECCAK_BASE", "GAS_KECCAK_PER_WORD", "GAS_CALLDATA_STANDARD_ZERO",
        "GAS_CALLDATA_STANDARD_NONZERO", "GAS_CALLDATA_7623_FLOOR_PER_TOKEN",
        "GAS_CALLDATA_7976_FLOOR_PER_BYTE", "GAS_CALLDATA_60_15_NONZERO",
        "GAS_CALLDATA_60_15_ZERO", "ASM_MODEL_INTERCEPT", "ASM_MODEL_PER_OP",
    }
    for node in ast.parse(source).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            name = node.targets[0].id
            if name in constant_names:
                literal = ast.get_source_segment(source, node.value)
                ns[name] = Fraction(literal) if name.startswith("ASM_") else ast.literal_eval(node.value)
    require(constant_names <= ns.keys(), "missing source constants")
    selected_functions(source, {
        "normalize_calldata_model", "evm_keccak_gas", "calldata_token_counts",
        "calldata_standard_gas", "calldata_floor_gas", "compute_total_verify_gas",
        "th_bytes", "prf_bytes", "hmsg_bytes", "prfmsg_bytes", "compute_nu",
        "compute_size", "compute_signing_time", "compute_verification_time",
        "estimate_contract_verify_gas",
    }, ns)
    profiles = [
        (16, [14, 1, 9, 17, 17, 6, 50, 180]),
        (16, [13, 1, 9, 17, 20, 6, 50, 181]),
        (20, [24, 2, 7, 18, 18, 7, 46, 198]),
        (20, [26, 2, 8, 15, 19, 7, 46, 199]),
        # Structural edge cases; these are not secure witnesses.
        (16, [3, 1, 1, 1, 1, 2, 128, 64]),
        (16, [6, 3, 2, 1, 22, 3, 81, 162]),
    ]
    rows = []
    for logq, params in profiles:
        h, d, k, a, z, w, length, target = params
        ns["compute_wots_l"] = lambda scheme, radix, length=length: length
        scheme = "W+C_F+C"
        args = (h, d, a, k, w, target, scheme)
        size = ns["compute_size"](h, d, a, k, w, scheme)
        hashes = ns["compute_verification_time"](*args)["hashes"]
        signing = ns["compute_signing_time"](*args, include_worst=False)["hashes"]
        signing += 2 * ((1 << z) - (1 << a))
        calibration = ns["estimate_contract_verify_gas"](*args)
        expected_calibration = round(ns["ASM_MODEL_INTERCEPT"] + ns["ASM_MODEL_PER_OP"] * (hashes + 1))
        require(calibration == expected_calibration, "source calibration is not raw H+1")
        track_gas = ns["compute_total_verify_gas"](size, execution_gas(hashes))["total_verify_gas"]
        actual = [size, hashes, track_gas, signing, 1 << logq]
        require(actual == metrics(1 << logq, *params), "source cost correspondence failed")
        source_total = ns["compute_total_verify_gas"](size, calibration)["total_verify_gas"]
        risk_lo, risk_hi = risk_interval(1 << logq, h, k - 1, a)
        risk_status = ("secure under the stated predicate" if risk_hi * (1 << 128) <= UNIT << z
                       else "insecure under the stated predicate" if risk_lo * (1 << 128) > UNIT << z
                       else "undecided")
        rows.append({"parameters": params, "task_tuple": actual, "effective_risk_status": risk_status,
                     "source_calibrated_ops": hashes + 1, "source_calibrated_total_gas": source_total})

    selected_functions((directory / "security.sage").read_text(),
                       {"pow", "qhitprob", "p_forge_fors"}, ns)
    security_checks = 0
    for q in (1, 3, 8):
        for h in (1, 4):
            for m in (0, 1, 3):
                for a in (1, 4):
                    exact = sum(ns["qhitprob"](q, r, 1 << h)
                                * ns["p_forge_fors"](r, m, 1 << a) for r in range(1, q + 1))
                    lower, upper = risk_interval(q, h, m, a)
                    require(Fraction(lower, UNIT) <= exact <= Fraction(upper, UNIT),
                            "source risk correspondence failed")
                    security_checks += 1
    return {"checks_passed": ["all five pinned-source SHA256 checks",
                              "six source-extracted byte/raw-H/signing/track-gas profiles",
                              "six calibrated-operation checks (ops=raw H+1)",
                              f"{security_checks} exact source-extracted effective-risk checks"],
            "adapters": ["Python rational division instead of Sage arithmetic",
                         "explicit l replaces source floor-log length helper",
                         "z>=a costs source signer plus 2*(2^z-2^a)",
                         "generic FORS leaf exponent replaced by k-1; sum starts at r=1",
                         "source calibration decimals read as exact rationals",
                         "task gas uses raw H and its short exact decimals"],
            "not_checked": ["literal Sage execution", "full security reduction", "EVM execution"],
            "profiles": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, required=True)
    parser.add_argument("--download", action="store_true")
    parser.add_argument("--record", type=Path)
    args = parser.parse_args()
    report = check(args.source_dir, args.download)
    data = json.dumps(report, indent=2) + "\n"
    if args.record:
        args.record.write_text(data, encoding="utf-8")
    print(data, end="")


if __name__ == "__main__":
    main()
