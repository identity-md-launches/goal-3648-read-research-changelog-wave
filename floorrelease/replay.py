#!/usr/bin/env python3
"""Export and replay one local Lean theorem with the supplied offline tools."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

RELEASE = Path(__file__).resolve().parent
sys.path.insert(0, str(RELEASE.parent))

from floorcheck.run import ALLOWED, BIN, MODULE, PACKAGES, ROOT, CheckError, OfflineBuild
from floorrelease.vendor.export import (
    MAX_EXPORT, MAX_STATEMENT, Export, audit, display_name, qualified, semantics, unique,
)
from floorrelease.vendor.problem_check import require, sha, stable_json

LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB_COMMIT = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
PROTOCOL_COMMIT = "5c34c5d6d50e8e4da0932cbbf3d692315ea662f7"
SELF_MODULE = "FloorStudy.Model"
SELF_THEOREM = "FloorStudy.trackGas_230"
SELF_REPORT = RELEASE / "trackGas_230.report.json"
PROBE = "floorrelease.TrackGasProbe"
PROOF = "proof.ndjson"
BASELINE = "baseline.ndjson"
REPORT = "report.json"
THEOREM_NAME = re.compile(r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*")
STANDALONE_RENDER_LIMIT = 16 * 1024 * 1024
PRIMITIVES = (
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft",
    "Nat.shiftRight", "String.ofList", "Char.ofNat", "List", "eagerReduce",
    "Nat", "String", "String.mk", "Char", "optParam", "autoParam", "semiOutParam",
    "outParam", "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
)
KERNELS = (
    ("leanchecker", "--silent", "--from-export", PROOF),
    ("leanchecker-paranoid", "--silent", "--from-export", PROOF),
    ("lean4lean", "--import", PROOF),
    ("nanoda_bin", "nanoda.json"),
    ("con-leche", PROOF),
    ("con-ron", PROOF),
)


class ReplayBuild(OfflineBuild):
    def __init__(self):
        super().__init__()
        self.sysroot = BIN.parent.resolve()
        self.env["LEAN_SYSROOT"] = str(self.sysroot)
        manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
        packages = {p["name"]: p["rev"] for p in manifest["packages"]}
        require(packages.get("mathlib") == MATHLIB_COMMIT, "Mathlib manifest pin mismatch")
        self.libraries = [(PACKAGES / name / ".lake/build/lib/lean").resolve() for name in packages]
        self.trusted_env = {**self.env, "LEAN_PATH": os.pathsep.join(map(str, self.libraries))}
        version = self.lean("--version")
        require("version 4.36.0," in version and f"commit {LEAN_COMMIT}," in version,
                "Lean toolchain pin mismatch")
        for binary, *_ in KERNELS:
            require((BIN / binary).is_file(), f"missing pinned binary: {binary}")

    def lean(self, *args, env=None):
        return super().lean("--trust=0", *args, env=env)

    def check_owner(self, module, theorem):
        source = self.build / "SelectTheorem.lean"
        source.write_text(f"""import {module}
import Lean

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let name := `{theorem}
  let some (.thmInfo _) := env.find? name
    | throwError "expected a proved theorem: {{name}}"
  let some owner := env.getModuleIdxFor? name
    | throwError "theorem has no defining module: {{name}}"
  unless env.getModuleIdx? `{module} == some owner do
    throwError "theorem {{name}} is not declared in {module}"
""", encoding="utf-8")
        self.lean(source)

    def baseline_imports(self):
        """Find the pinned library imports at the boundary of the local build."""
        imports = {"Init"}
        libraries = [*self.libraries, self.sysroot / "lib/lean"]
        for module in self.done:
            source = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
            for entry in self.lean("--deps", source).splitlines():
                olean = Path(entry).resolve()
                if olean.is_relative_to(self.build):
                    continue
                for library in libraries:
                    if olean.is_relative_to(library):
                        name = ".".join(olean.relative_to(library).with_suffix("").parts)
                        require(MODULE.fullmatch(name), f"invalid baseline import: {name}")
                        imports.add(name)
                        break
                else:
                    raise ValueError(f"dependency outside pinned libraries: {olean}")
        return sorted(imports)


def file_hash(path):
    hasher = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            hasher.update(chunk)
    return hasher.hexdigest()


def write_json(path, value):
    path.write_text(stable_json(value) + "\n", encoding="utf-8")


def read_export(path):
    result = Export.read(path)
    require(result.metadata["lean"]["githash"] == LEAN_COMMIT, "NDJSON Lean commit mismatch")
    require(result.metadata["exporter"] == {"name": "lean4export", "version": "3.1.0"},
            "NDJSON exporter pin mismatch")
    return result


def run_kernels(directory, env, export_hash):
    write_json(directory / "nanoda.json", {
        "use_stdin": False,
        "export_file_path": PROOF,
        "permitted_axioms": sorted(ALLOWED),
        "unpermitted_axiom_hard_error": True,
        "num_threads": 2,
        "nat_extension": True,
        "string_extension": True,
    })
    outcomes = {}
    proof = directory / PROOF
    for binary, *args in KERNELS:
        require(file_hash(proof) == export_hash, "NDJSON changed before " + binary)
        log_path = directory / (binary + ".log")
        with log_path.open("wb") as log:
            result = subprocess.run([str(BIN / binary), *args], cwd=directory, env=env,
                                    stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT)
        require(file_hash(proof) == export_hash, "NDJSON changed during " + binary)
        outcomes[binary] = {"exit_code": result.returncode, "export_hash": export_hash}
        print(f"{binary} exited {result.returncode}", flush=True)
    return outcomes


def semantic_report(theorem, directory, build):
    imports = build.baseline_imports()
    plan = build.build / "baseline-plan.json"
    write_json(plan, {"imports": imports, "exports": [str(directory / PROOF)]})
    command = [str(BIN / "lean"), "--trust=0", "--run",
               str(RELEASE / "vendor/ExportBaseline.lean"), str(plan)]
    with (directory / BASELINE).open("wb") as output, (directory / "baseline.log").open("wb") as log:
        result = subprocess.run(command, cwd=directory, env=build.trusted_env,
                                stdin=subprocess.DEVNULL, stdout=output, stderr=log)
    require(result.returncode == 0, f"baseline exporter exited {result.returncode} (see baseline.log)")
    candidate = read_export(directory / PROOF)
    baseline = read_export(directory / BASELINE)
    anchors = {qualified(name) for name in (*PRIMITIVES, *ALLOWED)}
    require(anchors <= baseline.constants.keys(), "trusted baseline missing primitive or allowed axiom")
    require(anchors <= candidate.constants.keys(), "theorem export missing primitive or allowed axiom")
    trusted, closure, axioms = audit(candidate, baseline, theorem, ALLOWED)
    statement, statement_hash, definition_hash, _ = semantics(
        candidate, theorem, trusted, max_statement=STANDALONE_RENDER_LIMIT,
    )
    rendered = statement.encode("utf-8")
    (directory / "formal-statement.txt").write_bytes(rendered)
    return {
        "axioms": axioms,
        "baseline_hash": file_hash(directory / BASELINE),
        "baseline_imports": imports,
        "declaration_closure": sorted(map(display_name, closure)),
        "definition_closure_hash": definition_hash,
        "formal_statement": statement,
        "proposition": statement.split("\n", 1)[0].removeprefix("theorem : "),
        "proposition_hash": sha(rendered),
        "rendered_utf8_bytes": len(rendered),
        "statement_hash": statement_hash,
        "trusted_declarations_compared": len(candidate.constants.keys() & trusted.keys()),
    }


def replay(module, theorem, output=None, *, self_check=False):
    require(isinstance(module, str) and MODULE.fullmatch(module), "invalid module name")
    require(isinstance(theorem, str) and THEOREM_NAME.fullmatch(theorem), "invalid theorem name")
    build = ReplayBuild()
    if self_check:
        build.check(PROBE)
    build.compile(module)
    build.check_owner(module, theorem)

    directory = (output or build.build / "replay").absolute()
    directory.mkdir(parents=True, exist_ok=True)
    require(not any(directory.iterdir()), f"output directory must be empty: {directory}")
    print(f"Replay directory {directory}", flush=True)
    proof = directory / PROOF
    with proof.open("xb") as stream:
        build.export(module, "--", theorem, *PRIMITIVES, *sorted(ALLOWED), stdout=stream)
    require(0 < proof.stat().st_size <= MAX_EXPORT, "NDJSON export outside size bound")
    proof.chmod(0o444)
    export_hash = file_hash(proof)
    report = {
        "schema_version": 1,
        "module": module,
        "theorem": theorem,
        "lean_commit": LEAN_COMMIT,
        "mathlib_commit": MATHLIB_COMMIT,
        "protocol_commit": PROTOCOL_COMMIT,
        "trust": 0,
        "export_format": "3.1.0",
        "export_hash": export_hash,
        "export_bytes": proof.stat().st_size,
        "kernels": run_kernels(directory, build.trusted_env, export_hash),
    }
    try:
        report["audit"] = semantic_report(theorem, directory, build)
        require(file_hash(proof) == export_hash, "NDJSON changed during semantic audit")
    except (OSError, ValueError, TypeError, KeyError, RecursionError) as error:
        report.pop("audit", None)
        report["audit_error"] = str(error)

    rendered_bytes = report.get("audit", {}).get("rendered_utf8_bytes")
    report["hosted_size"] = {
        "eligible": rendered_bytes is not None and rendered_bytes <= MAX_STATEMENT,
        "under_target": rendered_bytes is not None and rendered_bytes < 20000,
        "limit_bytes": MAX_STATEMENT,
        "target_bytes": 20000,
    }
    failed = [name for name, result in report["kernels"].items() if result["exit_code"] != 0]
    report["standalone_pass"] = not failed and "audit" in report
    write_json(directory / REPORT, report)
    print(f"Export SHA-256 {export_hash}")
    if failed:
        print("Rejected by " + ", ".join(failed) + " (see kernel logs)", file=sys.stderr)
    if "audit_error" in report:
        print("Audit rejected: " + report["audit_error"], file=sys.stderr)
    elif rendered_bytes is not None:
        print(f"Audited {len(report['audit']['declaration_closure'])} declarations in theorem closure")
        print(f"Axioms {report['audit']['axioms']}")
        size = report["hosted_size"]
        print(f"Hosted size eligible: {size['eligible']} ({rendered_bytes} UTF-8 bytes, "
              f"limit {size['limit_bytes']}, under {size['target_bytes']} target: {size['under_target']})")
    print(f"Standalone pass: {report['standalone_pass']}")
    print(f"Report {directory / REPORT}", flush=True)
    return report


def read_report(path):
    report = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)
    require(isinstance(report, dict) and report.get("schema_version") == 1
            and report.get("standalone_pass") is True, "expected a successful v1 report")
    return report


def compare_reports(actual, recorded):
    differences = sorted(key for key in actual.keys() | recorded.keys()
                         if stable_json(actual.get(key)) != stable_json(recorded.get(key))
                         or key not in actual or key not in recorded)
    require(not differences, "recorded report differs in: " + ", ".join(differences))


def verify_report(path, output=None):
    recorded = read_report(path)
    actual = replay(recorded["module"], recorded["theorem"], output)
    require(actual["standalone_pass"], "recorded theorem failed fresh replay")
    compare_reports(actual, recorded)
    for filename, expected_hash in (
        (PROOF, actual["export_hash"]),
        (BASELINE, actual["audit"]["baseline_hash"]),
        ("formal-statement.txt", actual["audit"]["proposition_hash"]),
    ):
        artifact = path.parent / filename
        if artifact.exists() or artifact.is_symlink():
            require(artifact.is_file() and not artifact.is_symlink(),
                    f"recorded {filename} must be a regular file")
            require(file_hash(artifact) == expected_hash, f"recorded {filename} differs from fresh replay")
    print(f"Verified report {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--self-check", action="store_true", help=f"replay {SELF_THEOREM}")
    mode.add_argument("--module", help="defining module of the selected theorem")
    mode.add_argument("--verify-report", type=Path, help="rebuild and verify a recorded report.json")
    parser.add_argument("--theorem", help="fully qualified theorem name (with --module)")
    parser.add_argument("--output", type=Path, help="empty output directory (default: fresh scratch directory)")
    args = parser.parse_args()
    if bool(args.module) != bool(args.theorem):
        parser.error("--module and --theorem must be used together")
    try:
        if args.verify_report:
            verify_report(args.verify_report, args.output)
            return 0
        if args.self_check:
            report = replay(SELF_MODULE, SELF_THEOREM, args.output, self_check=True)
            if report["standalone_pass"]:
                compare_reports(report, read_report(SELF_REPORT))
                print(f"Verified checked-in report {SELF_REPORT.name}")
        else:
            report = replay(args.module, args.theorem, args.output)
        return 0 if report["standalone_pass"] else 1
    except (CheckError, OSError, ValueError, TypeError, KeyError, RecursionError,
            subprocess.CalledProcessError) as error:
        print(f"floorrelease: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
