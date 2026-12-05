#!/usr/bin/env python3
"""Build the combined Lean interface and audit its kernel dependencies."""

from pathlib import Path
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
PROJECT = ROOT / "test/scratch/floor-integration"
LEAN_VERSION = "4.36.0"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SOURCES = ("FloorStudy.lean", "FloorStudy/Prior.lean",
           "FloorStudy/Model.lean", "FloorStudy/Gas.lean")
EXPORTS = """
porsTree porsBytes porsVerifier porsSigning PorsAdmissible
forsBytes forsVerifier forsSigning ForsAdmissible Feasible
pors_feasible fors_feasible feasible_box byte_projection byte_set_eq
byte_minima byte_minima_16 byte_minima_20 byte_floor_16 byte_floor_20
roundHalfEvenMilli trackGas trackGas_eq_headlineGas roundHalfEvenMilli_close
forsOps porsOps forsOps_eq porsOps_eq trackGas_pr132 trackGas_floor_raw
execNum roundHalfEvenDiv execGas headlineGas ratRoundHalfEven
floor_natCast_div roundHalfEvenDiv_eq_ratRound exec_rational_eq
execGas_eq_ratRound headlineGas_eq_rat execGas_lt_iff execGas_le_iff
roundHalfEvenDiv_bounds execGas_strictMono execGas_mono
headlineGas_mono_left headlineGas_mono_right headlineGas_mono
headlineGas_strictMono_right_of_exec headlineGas_lt_iff headlineGas_le_iff
headlineGas_lt_iff_bounds headlineGas_3188_208 headlineGas_3672_272
headlineGas_2792_449 headlineGas_3000_450 execGas_208 execGas_272
execGas_449 execGas_450 headlineGas_3188_208_both_tight
lt_127520_iff le_127520_iff not_lt_127520_at_3188 eq_127520_at_3188_iff
lt_147693_iff le_147693_iff lt_147693_at_3672_iff eq_147693_at_3672_iff
execNum_230 exec_rational_230 execGas_230 ratRoundHalfEven_230 mathlib_round_230
""".split()

PROBE = """import FloorStudy

open FloorStudy

theorem check_byte_projection (p B : Nat) :
    (∃ H s, Feasible p B H s) ↔ (SignatureSize.pors p B ∨ SignatureSize.fors p B) :=
  byte_projection p B

theorem check_byte_minima_16 : IsLeast {B : Nat | ∃ H s, Feasible 16 B H s} 2792 :=
  byte_minima_16

theorem check_byte_minima_20 : IsLeast {B : Nat | ∃ H s, Feasible 20 B H s} 3000 :=
  byte_minima_20

theorem check_metric (B H : Nat) : trackGas B H = headlineGas B H :=
  trackGas_eq_headlineGas B H

theorem check_exact_rounding (B H : Nat) :
    (trackGas B H : Int) =
      max (16 * (B : Int) + ratRoundHalfEven (36117.58 + 194.204 * (H : ℚ))) (40 * (B : Int)) := by
  rw [trackGas_eq_headlineGas, headlineGas_eq_rat]

theorem check_execution : execGas 230 = 80784 := execGas_230
example : execGas 230 = 80784 := by decide
example : roundHalfEvenMilli 2500 = 2 ∧ roundHalfEvenMilli 3500 = 4 := by decide
example : roundHalfEvenMilli 2499 = 2 ∧ roundHalfEvenMilli 2501 = 3 := by decide
"""
PROBE_THEOREMS = """
check_byte_projection check_byte_minima_16 check_byte_minima_20
check_metric check_exact_rounding check_execution
""".split()

AXIOM_REPORT = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
    re.MULTILINE,
)


def run(command, env):
    print("+", " ".join(map(str, command)), flush=True)
    result = subprocess.run(command, cwd=PROJECT, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def copy_inputs():
    for name in (*SOURCES, "lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        data = (ROOT / name).read_bytes()
        dest = PROJECT / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.is_file() or dest.read_bytes() != data:
            dest.write_bytes(data)


def warm_mathlib(env):
    modules = sorted({
        module
        for name in SOURCES
        for module in re.findall(r"^import (Mathlib[.\w]*)$",
                                 (PROJECT / name).read_text(encoding="utf-8"), re.MULTILINE)
    })
    mathlib_build = PROJECT / ".lake/packages/mathlib/.lake/build/lib/lean"
    if all((mathlib_build / (module.replace(".", "/") + ".olean")).is_file()
           for module in modules):
        return
    try:
        run(["lake", "exe", "cache", "get", *modules], env)
    except subprocess.CalledProcessError:
        print("Mathlib cache unavailable. Lake will build from source.", flush=True)


def check_axioms(output, names):
    reports = {}
    for name, dependencies in AXIOM_REPORT.findall(output):
        if name in reports:
            raise ValueError(f"duplicate axiom report for {name}")
        reports[name] = {axiom.strip() for axiom in dependencies.split(",") if axiom.strip()}
    if reports.keys() != set(names):
        raise ValueError(f"unexpected axiom report names: {sorted(reports.keys() ^ set(names))}")
    for name, dependencies in reports.items():
        if forbidden := dependencies - ALLOWED_AXIOMS:
            raise ValueError(f"{name} depends on forbidden axioms: {sorted(forbidden)}")


def main():
    copy_inputs()
    env = dict(os.environ, MATHLIB_CACHE_DIR=str(PROJECT / ".mathlib-cache"))
    local_bin = PROJECT.parent / f"lean-{LEAN_VERSION}-linux/bin"
    if (local_bin / "lake").is_file():
        env["PATH"] = os.pathsep.join((str(local_bin), env.get("PATH", "")))
    version = run(["lake", "--version"], env)
    if not re.search(rf"\bLean version {re.escape(LEAN_VERSION)}\b", version):
        raise ValueError(f"expected Lean {LEAN_VERSION}")
    warm_mathlib(env)
    # Build the root target to exercise the actual combined imports.
    run(["lake", "build", "FloorStudy"], env)

    names = ["SignatureSize.full_word_minima",
             *(f"FloorStudy.{name}" for name in EXPORTS), *PROBE_THEOREMS]
    probe = PROJECT / "IntegrationCheck.lean"
    probe.write_text(PROBE + "\n".join(f"#print axioms {name}" for name in names) + "\n",
                     encoding="utf-8")
    output = run(["lake", "env", "lean", probe.name], env)
    check_axioms(output, names)
    print(f"PASS: combined imports, byte projection and minima, exact gas bridge, "
          f"nearest-even execution at H=230 (80784), and {len(names)} axiom reports.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(f"Integration check failed: {error}")
