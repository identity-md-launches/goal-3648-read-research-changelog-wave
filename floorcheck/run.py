#!/usr/bin/env python3
"""Offline Lean elaboration and probe checking; no Lake invocation."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".imd/fetch/lean/lean-4.36.0-linux/bin"
PACKAGES = ROOT / ".imd/fetch/lean-packages"
PRIOR_SHA = "029f285a94d25602a04e10039d40add292cfb5b36197faa4cf70bcd06a27a9b1"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULE = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")
REPORT = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
BASE = "FloorStudy.VerifyBase.Probe"
BASE_NAMES = {"FloorStudy.VerifyBase.probe_" + suffix for suffix in
              ("byte_minima_16", "byte_minima_20", "trackGas_230", "lower_sound")}


class CheckError(Exception):
    pass


def check_source(source):
    """Reject forbidden proof shortcuts, ignoring nested comments and strings."""
    text = source.read_text()
    token_re = re.compile(r'--[^\n]*|"(?:\\.|[^"\\])*"|[\w]+|.', re.DOTALL)
    i = 0
    depth = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth:
            if text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        else:
            match = token_re.match(text, i)
            token = match.group()
            if token in {"sorry", "admit", "native_decide", "bv_decide"}:
                line = text.count("\n", 0, i) + 1
                raise CheckError(f"{source}:{line}: forbidden proof shortcut {token}")
            i = match.end()


class OfflineBuild:
    """A fresh build, with reusable subprocess env for leanexport."""
    def __init__(self):
        prior = ROOT / "FloorStudy/Prior.lean"
        if hashlib.sha256(prior.read_bytes()).hexdigest() != PRIOR_SHA:
            raise CheckError("Prior.lean SHA256 mismatch")
        for binary in ("lean", "leanexport"):
            if not (BIN / binary).is_file():
                raise CheckError(f"missing pinned binary: {binary}")
        manifest = json.loads((ROOT / "lake-manifest.json").read_text())
        libs = []
        for package in manifest["packages"]:
            name = package["name"]
            if not MODULE.fullmatch(name) or "." in name:
                raise CheckError(f"invalid package name: {name}")
            lib = PACKAGES / name / ".lake/build/lib/lean"
            if not (PACKAGES / name).is_dir():
                raise CheckError(f"missing fetched package: {lib}")
            libs.append(lib)
        scratch = ROOT / "test/scratch"
        scratch.mkdir(parents=True, exist_ok=True)
        self.build = Path(tempfile.mkdtemp(prefix="floorcheck-", dir=scratch))
        self.env = os.environ.copy()
        self.env["PATH"] = str(BIN) + os.pathsep + self.env.get("PATH", "")
        self.env["LEAN_PATH"] = os.pathsep.join(map(str, [self.build, *libs]))
        self.env.pop("LEAN_SRC_PATH", None)
        self.done = []
        self.active = set()

    def lean(self, *args, env=None):
        proc = subprocess.run([str(BIN / "lean"), *map(str, args)],
                              cwd=ROOT, env=self.env if env is None else env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True)
        if proc.returncode:
            print(proc.stdout, end="", flush=True)
            raise CheckError(f"Lean exited {proc.returncode}: {args}")
        return proc.stdout

    def compile(self, module):
        if not MODULE.fullmatch(module):
            raise CheckError(f"invalid module: {module}")
        if module in self.done:
            return ""
        if module in self.active:
            raise CheckError(f"cyclic local import: {module}")
        self.active.add(module)
        rel = Path(*module.split("."))
        source = ROOT / rel.with_suffix(".lean")
        if not source.is_file():
            raise CheckError(f"missing local source: {source}")
        check_source(source)
        # Lean parses the header itself, including comments and multi-imports.
        # Only dependency discovery sees the source root; elaboration sees fresh
        # oleans and the read-only fetched package libraries, never stale oleans.
        discovery = dict(self.env)
        discovery["LEAN_PATH"] = str(ROOT) + os.pathsep + self.env["LEAN_PATH"]
        deps = self.lean("--deps", source, env=discovery)
        for line in deps.splitlines():
            dep = Path(line)
            if dep.suffix != ".olean":
                raise CheckError(f"unexpected dependency output: {line}")
            if dep.is_relative_to(ROOT):
                r = dep.relative_to(ROOT)
                if r.parts[0] not in (".imd", "test"):
                    self.compile(".".join(r.with_suffix("").parts))
                    continue
            if not dep.is_file():
                raise CheckError(f"missing imported olean: {dep}")
        output = self.build / rel.with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        print(f"Elaborating {module}", flush=True)
        result = self.lean("-DautoImplicit=false", "-o", output, source)
        print(result, end="", flush=True)
        if not output.is_file():
            raise CheckError(f"no olean produced for {module}")
        if re.search(r"declaration uses 'sorry'", result):
            raise CheckError(f"sorry in {module}")
        self.active.remove(module)
        self.done.append(module)
        return result

    def export(self, *args, **kwargs):
        """Run pinned leanexport with the exact same compiled module search path."""
        return subprocess.run([str(BIN / "leanexport"), *args], cwd=ROOT,
                              env=self.env, check=True, **kwargs)

    def check(self, module):
        result = self.compile(module)
        reports = {}
        for name, axioms in REPORT.findall(result):
            used = {a.strip() for a in axioms.split(",") if a.strip()}
            if used - ALLOWED:
                raise CheckError(f"{name}: disallowed axioms {sorted(used - ALLOWED)}")
            reports[name] = used
        if not reports:
            raise CheckError("probe produced no axiom reports")
        if module == BASE and not BASE_NAMES <= reports.keys():
            raise CheckError(f"missing expected reports: {sorted(BASE_NAMES - reports.keys())}")
        # Verify reported names against actual imported theorem declarations.
        # Require a report for every exported theorem of the probe module.
        audit = self.build / "Audit.lean"
        names = ", ".join(json.dumps(name) for name in sorted(reports))
        audit.write_text(f"""import {module}
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{module} | throwError "missing probe module"
  let reported : List String := [{names}]
  let mut found : List String := []
  for c in env.header.moduleData[idx.toNat]!.constants do
    if let .thmInfo t := c then
      if !t.name.isInternal then
        let name := t.name.toString
        unless reported.contains name do
          throwError "missing axiom report for {{t.name}}"
        let axs ← collectAxioms t.name
        for ax in axs do
          unless [`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "disallowed axiom {{ax}} in {{t.name}}"
        found := name :: found
  if found.isEmpty then throwError "no exported probe theorems"
  for name in reported do
    unless found.contains name do throwError "not a probe theorem: {{name}}"
""")
        print(self.lean(audit), end="", flush=True)
        print("Local modules (dependency order): " + ", ".join(self.done))
        print(f"Checked {len(reports)} probe declarations; build: {self.build}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module")
    args = parser.parse_args()
    try:
        OfflineBuild().check(args.module)
    except (CheckError, OSError, ValueError, KeyError) as exc:
        print(f"floorcheck: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
