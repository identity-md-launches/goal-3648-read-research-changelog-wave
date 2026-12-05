#!/usr/bin/env python3
"""Integration check for the FloorStudy model/gas interface.

Run from the repository root:

    python3 -B certificates/integration/check.py

The check has two phases and fails (exit 1) on any missing theorem or mismatch.

1. Static phase (standard library only): source pins, combined imports, a single
   canonical `execGas`/`headlineGas`, forbidden tactics and axiom declarations,
   presence of every exported name, and an exact rational recomputation of the
   headline gas metric (including the H = 230 tie, which must round to 80784).
2. Lean phase: Lean 4.36.0 builds the aggregate `FloorStudy` module (which imports
   `FloorStudy.Prior`, `FloorStudy.Model` and `FloorStudy.Gas` together) and a
   probe that restates the named byte theorems, the metric equality and the
   nearest-even behaviour with explicit types, then audits `#print axioms` for every
   export against {propext, Classical.choice, Quot.sound}.

Everything the check builds or downloads lives under `test/scratch/`; nothing is
written elsewhere in the repository.  If no Lake for Lean 4.36.0 is found on PATH,
in `$ELAN_HOME/bin`, `~/.elan/bin` or `test/scratch/`, the official Lean 4.36.0
release archive for this platform is downloaded from GitHub, verified against the
SHA-256 digest pinned below, and unpacked under `test/scratch/`.  The pinned
Mathlib dependencies are fetched shallowly at their manifest revisions and Mathlib's
build cache is used for the imported modules.
"""

import hashlib
import json
import os
import platform
import re
import shutil
import stat
import subprocess
import sys
import zipfile
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRATCH = ROOT / "test" / "scratch"
PROJECT = SCRATCH / "floor-integration"
TOOLCHAINS = SCRATCH / "floor-toolchains"
LEAN_VERSION = "4.36.0"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PRIOR_SHA256 = "029f285a94d25602a04e10039d40add292cfb5b36197faa4cf70bcd06a27a9b1"

# SHA-256 digests published by GitHub for the official v4.36.0 release assets.
RELEASE_SHA256 = {
    "lean-4.36.0-darwin.tar.zst": "476f9dcf7bee6a070e39a6b15cab7ada48b0086bd91d6e61aa1a454d3da409ce",
    "lean-4.36.0-darwin.zip": "39d519550cc574ff8814f5a7d3da9bcc8fd8e27c37ac79ef75a23b66b18fa5e2",
    "lean-4.36.0-darwin_aarch64.tar.zst": "49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd",
    "lean-4.36.0-darwin_aarch64.zip": "35ea8a8eba3d014feb16414610454322f6aad7679f8f0d9f09fb63754bb16e39",
    "lean-4.36.0-linux.tar.zst": "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb",
    "lean-4.36.0-linux.zip": "92a996be487b48e1c2f2985be6b150490475c94d02f5a5e26665a9dab780902a",
    "lean-4.36.0-linux_aarch64.tar.zst": "35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726",
    "lean-4.36.0-linux_aarch64.zip": "3f738f79418929e215b69661c7cc34dba193ee1db648cb9b5020efbd9118bab6",
}
RELEASE_URL = "https://github.com/leanprover/lean4/releases/download/v{v}/{name}"

SOURCES = ("FloorStudy.lean", "FloorStudy/Prior.lean",
           "FloorStudy/Model.lean", "FloorStudy/Gas.lean")
PINS = ("lakefile.toml", "lake-manifest.json", "lean-toolchain")

MODEL_EXPORTS = """
porsTree porsBytes porsVerifier porsSigning PorsAdmissible
forsBytes forsVerifier forsSigning ForsAdmissible Feasible
pors_feasible fors_feasible feasible_box byte_projection byte_set_eq
byte_minima byte_minima_16 byte_minima_20 byte_floor_16 byte_floor_20
roundHalfEvenMilli trackGas trackGas_eq_headlineGas trackGas_exec
trackGas_eq_rat roundHalfEvenMilli_eq_ratRound trackGas_230
roundHalfEvenMilli_close
forsOps porsOps forsOps_eq porsOps_eq trackGas_pr132 trackGas_floor_raw
""".split()
GAS_EXPORTS = """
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
EXPORTS = MODEL_EXPORTS + GAS_EXPORTS
# Declarations that must have exactly one definition, in FloorStudy/Gas.lean.
CANONICAL_IN_GAS = ("execNum", "roundHalfEvenDiv", "execGas", "headlineGas", "ratRoundHalfEven")

PROBE = r"""import FloorStudy

open FloorStudy

/-! Named byte theorems, restated with their exact types. -/

theorem check_byte_projection (p B : Nat) :
    (∃ H s, Feasible p B H s) ↔ (SignatureSize.pors p B ∨ SignatureSize.fors p B) :=
  byte_projection p B

theorem check_byte_minima_16 : IsLeast {B : Nat | ∃ H s, Feasible 16 B H s} 2792 :=
  byte_minima_16

theorem check_byte_minima_20 : IsLeast {B : Nat | ∃ H s, Feasible 20 B H s} 3000 :=
  byte_minima_20

theorem check_byte_floor_16 :
    (∃ H s, Feasible 16 2792 H s) ∧ ∀ B H s, Feasible 16 B H s → 2792 ≤ B :=
  byte_floor_16

theorem check_byte_floor_20 :
    (∃ H s, Feasible 20 3000 H s) ∧ ∀ B H s, Feasible 20 B H s → 3000 ≤ B :=
  byte_floor_20

theorem check_feasible_box {p B H s : Nat} (h : Feasible p B H s) :
    H ≤ 450 ∧ s ≤ 10000000 :=
  feasible_box h

/-! Metric equality: one canonical implementation, exact nearest-even rounding. -/

theorem check_metric (B H : Nat) : trackGas B H = headlineGas B H :=
  trackGas_eq_headlineGas B H

theorem check_metric_unfolded (B H : Nat) :
    trackGas B H = max (16 * B + roundHalfEvenDiv (36117580 + 194204 * H) 1000) (40 * B) :=
  rfl

theorem check_milli_shared (n : Nat) : roundHalfEvenMilli n = roundHalfEvenDiv n 1000 :=
  rfl

theorem check_exact_rounding (B H : Nat) :
    (trackGas B H : Int) =
      max (16 * (B : Int) + ratRoundHalfEven (36117.58 + 194.204 * (H : ℚ))) (40 * (B : Int)) :=
  trackGas_eq_rat B H

theorem check_exact_rounding_via_gas (B H : Nat) :
    (trackGas B H : Int) =
      max (16 * (B : Int) + ratRoundHalfEven (36117.58 + 194.204 * (H : ℚ))) (40 * (B : Int)) := by
  rw [trackGas_eq_headlineGas, headlineGas_eq_rat]

theorem check_milli_rat (n : Nat) :
    (roundHalfEvenMilli n : Int) = ratRoundHalfEven ((n : ℚ) / 1000) :=
  roundHalfEvenMilli_eq_ratRound n

theorem check_ratRoundHalfEven_def (x : ℚ) :
    ratRoundHalfEven x =
      if x - ⌊x⌋ < 1 / 2 then ⌊x⌋
      else if 1 / 2 < x - ⌊x⌋ then ⌊x⌋ + 1
      else if ⌊x⌋ % 2 = 0 then ⌊x⌋ else ⌊x⌋ + 1 :=
  rfl

/-! H = 230: the exact value 80784.5 is a tie; nearest-even gives 80784. -/

theorem check_execution : execGas 230 = 80784 := execGas_230
theorem check_execution_rat :
    ratRoundHalfEven (36117.58 + 194.204 * ((230 : Nat) : ℚ)) = 80784 := ratRoundHalfEven_230
theorem check_exec_tie : (36117.58 + 194.204 * ((230 : Nat) : ℚ)) = 80784.5 := exec_rational_230
theorem check_track_230 (B : Nat) : trackGas B 230 = max (16 * B + 80784) (40 * B) := trackGas_230 B

example : execGas 230 = 80784 := by decide
example : execNum 230 = 80784500 := by decide
example : trackGas 0 230 = 80784 := by decide
example : roundHalfEvenMilli 2500 = 2 ∧ roundHalfEvenMilli 3500 = 4 := by decide
example : roundHalfEvenMilli 2499 = 2 ∧ roundHalfEvenMilli 2501 = 3 := by decide
example : trackGas 3204 316 = 148750 := by decide
example : trackGas 2792 449 = 167987 ∧ trackGas 3000 450 = 171509 := by decide

/-! Defining modules of the canonical gas declarations. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for n in [``FloorStudy.execNum, ``FloorStudy.roundHalfEvenDiv, ``FloorStudy.execGas,
      ``FloorStudy.headlineGas, ``FloorStudy.ratRoundHalfEven, ``FloorStudy.trackGas,
      ``FloorStudy.roundHalfEvenMilli, ``FloorStudy.Feasible] do
    match env.getModuleIdxFor? n with
    | some idx => logInfo m!"MODULE-OF {n} {env.header.moduleNames[idx.toNat]!}"
    | none => logInfo m!"MODULE-OF {n} <none>"

"""
PROBE_THEOREMS = """
check_byte_projection check_byte_minima_16 check_byte_minima_20
check_byte_floor_16 check_byte_floor_20 check_feasible_box
check_metric check_metric_unfolded check_milli_shared check_exact_rounding
check_exact_rounding_via_gas check_milli_rat check_ratRoundHalfEven_def
check_execution check_execution_rat check_exec_tie check_track_230
""".split()
EXPECTED_MODULES = {
    "FloorStudy.execNum": "FloorStudy.Gas",
    "FloorStudy.roundHalfEvenDiv": "FloorStudy.Gas",
    "FloorStudy.execGas": "FloorStudy.Gas",
    "FloorStudy.headlineGas": "FloorStudy.Gas",
    "FloorStudy.ratRoundHalfEven": "FloorStudy.Gas",
    "FloorStudy.trackGas": "FloorStudy.Model",
    "FloorStudy.roundHalfEvenMilli": "FloorStudy.Model",
    "FloorStudy.Feasible": "FloorStudy.Model",
}

AXIOM_REPORT = re.compile(
    r"'([^'\s]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
MODULE_REPORT = re.compile(r"MODULE-OF (\S+) (\S+)")
FORBIDDEN = re.compile(
    r"\bsorry\b|\badmit\b|\bnative_decide\b|\bbv_decide\b|\bdecide\s*\+\s*native\b"
    r"|^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+)*axiom\b"
    r"|\bimplemented_by\b|\bextern\b|\bunsafe\b|\bOfReduceBool\b|\bLean\.ofReduceBool\b"
    r"|\btrustCompiler\b|\bdebug\.skipKernelTC\b",
    re.MULTILINE)


class CheckError(Exception):
    pass


def fail(message):
    raise CheckError(message)


# ---------------------------------------------------------------------------
# Static phase
# ---------------------------------------------------------------------------

def strip_comments(text):
    """Remove Lean comments (nested block comments and line comments) and strings."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('""')
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    if depth:
        fail("unterminated block comment")
    return "".join(out)


def imports(text):
    return re.findall(r"^import\s+(\S+)\s*$", text, re.MULTILINE)


def declared(code, name):
    pattern = (r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
               r"(?:theorem|lemma|def|abbrev|instance)\s+" + re.escape(name) + r"(?=[\s:({\[⦃])")
    return len(re.findall(pattern, code, re.MULTILINE))


def headline_gas(B, H):
    """Exact headline metric: round half to even of the stated rational term."""
    exact = Fraction("36117.58") + Fraction("194.204") * H
    return max(16 * B + round(exact), 40 * B)  # round(Fraction) ties to even


def lean_round_half_even_div(n, d):
    """Transcription of FloorStudy.roundHalfEvenDiv."""
    q, r = divmod(n, d)
    if 2 * r < d:
        return q
    if d < 2 * r:
        return q + 1
    return q if q % 2 == 0 else q + 1


def static_checks():
    texts = {}
    for name in SOURCES + PINS:
        path = ROOT / name
        if not path.is_file():
            fail(f"missing {name}")
        texts[name] = path.read_text(encoding="utf-8")

    digest = hashlib.sha256((ROOT / "FloorStudy/Prior.lean").read_bytes()).hexdigest()
    if digest != PRIOR_SHA256:
        fail(f"FloorStudy/Prior.lean SHA-256 {digest} != credited {PRIOR_SHA256}")
    if texts["lean-toolchain"].strip() != f"leanprover/lean4:v{LEAN_VERSION}":
        fail(f"lean-toolchain is {texts['lean-toolchain'].strip()!r}, expected v{LEAN_VERSION}")

    code = {name: strip_comments(texts[name]) for name in SOURCES}
    root_imports = set(imports(code["FloorStudy.lean"]))
    for module in ("FloorStudy.Prior", "FloorStudy.Model", "FloorStudy.Gas"):
        if module not in root_imports:
            fail(f"FloorStudy.lean does not import {module}")
    model_imports = imports(code["FloorStudy/Model.lean"])
    if "FloorStudy.Gas" not in model_imports or "FloorStudy.Prior" not in model_imports:
        fail("FloorStudy/Model.lean must import FloorStudy.Prior and FloorStudy.Gas")
    if any(m.startswith("FloorStudy.") for m in imports(code["FloorStudy/Gas.lean"])):
        fail("FloorStudy/Gas.lean must stay standalone (no FloorStudy imports)")

    for name in SOURCES:
        match = FORBIDDEN.search(code[name])
        if match:
            line = code[name].count("\n", 0, match.start()) + 1
            fail(f"{name}:{line}: forbidden token {match.group(0).strip()!r}")

    for name in CANONICAL_IN_GAS:
        counts = {src: declared(code[src], name) for src in SOURCES}
        if counts["FloorStudy/Gas.lean"] != 1 or sum(counts.values()) != 1:
            fail(f"{name} must be defined exactly once, in FloorStudy/Gas.lean: {counts}")
    for name in MODEL_EXPORTS:
        if declared(code["FloorStudy/Model.lean"], name) != 1:
            fail(f"FloorStudy/Model.lean: missing or duplicate declaration {name}")
    for name in GAS_EXPORTS:
        if declared(code["FloorStudy/Gas.lean"], name) != 1:
            fail(f"FloorStudy/Gas.lean: missing or duplicate declaration {name}")

    manifest = json.loads(texts["lake-manifest.json"])
    if not any(p.get("name") == "mathlib" for p in manifest.get("packages", [])):
        fail("lake-manifest.json has no mathlib package")

    # Exact arithmetic replay of the metric over the whole raw-H box.
    for H in range(0, 451):
        exact = Fraction("36117.58") + Fraction("194.204") * H
        if exact != Fraction(36117580 + 194204 * H, 1000):
            fail(f"execNum mismatch at H={H}")
        if round(exact) != lean_round_half_even_div(36117580 + 194204 * H, 1000):
            fail(f"nearest-even mismatch at H={H}")
    ties = [H for H in range(451) if (36117580 + 194204 * H) % 1000 == 500]
    if 230 not in ties:
        fail("H=230 is not an exact tie")
    if round(Fraction("36117.58") + Fraction("194.204") * 230) != 80784:
        fail("execution gas at H=230 is not 80784")
    if lean_round_half_even_div(36117580 + 194204 * 230, 1000) != 80784:
        fail("roundHalfEvenDiv transcription at H=230 is not 80784")
    for (B, H), value in {(3188, 208): 127520, (3672, 272): 147693, (2792, 449): 167987,
                          (3000, 450): 171509, (3204, 316): 148750, (0, 230): 80784}.items():
        if headline_gas(B, H) != value:
            fail(f"headline gas G({B},{H}) = {headline_gas(B, H)}, expected {value}")
    print(f"static: Prior.lean pinned, combined imports, canonical gas in Gas.lean, "
          f"{len(EXPORTS)} declarations, no forbidden tokens, exact metric replay over "
          f"H<=450 ({len(ties)} ties, H=230 -> 80784)", flush=True)


# ---------------------------------------------------------------------------
# Lean phase
# ---------------------------------------------------------------------------

def run(command, env, cwd=PROJECT, capture=True):
    print("+", " ".join(map(str, command)), flush=True)
    result = subprocess.run([str(c) for c in command], cwd=str(cwd), env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    output = result.stdout or ""
    if capture:
        lines = output.splitlines()
        shown = lines if len(lines) <= 60 else ["..."] + lines[-60:]
        if shown:
            print("\n".join(shown), flush=True)
    if result.returncode != 0:
        fail(f"command failed with exit {result.returncode}: {' '.join(map(str, command))}")
    return output


def lake_version_ok(lake, env):
    try:
        result = subprocess.run([lake, "--version"], cwd=str(PROJECT), env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True, timeout=900)
    except (OSError, subprocess.SubprocessError):
        return False
    return result.returncode == 0 and re.search(
        rf"Lean version {re.escape(LEAN_VERSION)}\b", result.stdout or "") is not None


def release_asset():
    system, machine = platform.system(), platform.machine().lower()
    arm = machine in ("arm64", "aarch64")
    if system == "Darwin":
        stem = "darwin_aarch64" if arm else "darwin"
    elif system == "Linux":
        stem = "linux_aarch64" if arm else "linux"
    else:
        fail(f"no pinned Lean {LEAN_VERSION} release for {system}/{machine}")
    kind = "tar.zst" if shutil.which("zstd") and shutil.which("tar") else "zip"
    return f"lean-{LEAN_VERSION}-{stem}", f"lean-{LEAN_VERSION}-{stem}.{kind}"


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def download(url, dest):
    part = dest.with_name(dest.name + ".part")
    if shutil.which("curl"):
        run(["curl", "-fL", "--retry", "5", "--retry-delay", "3", "-sS", "-C", "-",
             "-o", part, url], dict(os.environ), cwd=TOOLCHAINS)
    else:
        import urllib.request
        print(f"+ download {url}", flush=True)
        with urllib.request.urlopen(url) as response, open(part, "wb") as out:
            shutil.copyfileobj(response, out, 1 << 20)
    part.replace(dest)


def extract_zip(archive, target):
    with zipfile.ZipFile(archive) as zf:
        for info in zf.infolist():
            out = (target / info.filename).resolve()
            if target.resolve() not in out.parents and out != target.resolve():
                fail(f"unsafe path in archive: {info.filename}")
            mode = info.external_attr >> 16
            if info.is_dir():
                out.mkdir(parents=True, exist_ok=True)
                continue
            out.parent.mkdir(parents=True, exist_ok=True)
            if stat.S_ISLNK(mode):
                os.symlink(zf.read(info).decode(), out)
                continue
            with zf.open(info) as src, open(out, "wb") as dst:
                shutil.copyfileobj(src, dst, 1 << 20)
            if mode & 0o777:
                os.chmod(out, mode & 0o777)


def bootstrap_toolchain():
    top, name = release_asset()
    bin_dir = TOOLCHAINS / top / "bin"
    if (bin_dir / "lake").is_file():
        return bin_dir
    TOOLCHAINS.mkdir(parents=True, exist_ok=True)
    archive = TOOLCHAINS / name
    if not archive.is_file():
        download(RELEASE_URL.format(v=LEAN_VERSION, name=name), archive)
    digest = sha256_file(archive)
    if digest != RELEASE_SHA256[name]:
        archive.unlink()
        fail(f"{name}: SHA-256 {digest} does not match the pinned release digest")
    staging = TOOLCHAINS / (top + ".staging")
    shutil.rmtree(staging, ignore_errors=True)
    staging.mkdir(parents=True)
    print(f"+ extract {name}", flush=True)
    if name.endswith(".tar.zst"):
        zstd = subprocess.Popen(["zstd", "-dc", str(archive)], stdout=subprocess.PIPE)
        tar = subprocess.run(["tar", "-xf", "-", "-C", str(staging)], stdin=zstd.stdout)
        zstd.stdout.close()
        if zstd.wait() != 0 or tar.returncode != 0:
            fail(f"could not extract {name}")
    else:
        extract_zip(archive, staging)
    if not (staging / top / "bin" / "lake").is_file():
        fail(f"{name} did not contain {top}/bin/lake")
    shutil.rmtree(TOOLCHAINS / top, ignore_errors=True)
    (staging / top).rename(TOOLCHAINS / top)
    shutil.rmtree(staging, ignore_errors=True)
    archive.unlink()
    return bin_dir


def find_lake(env):
    candidates = []
    if env.get("FLOORSTUDY_LAKE"):
        candidates.append(env["FLOORSTUDY_LAKE"])
    on_path = shutil.which("lake", path=env.get("PATH"))
    if on_path:
        candidates.append(on_path)
    elan_homes = [env.get("ELAN_HOME"), os.path.join(os.path.expanduser("~"), ".elan")]
    candidates += [os.path.join(h, "bin", "lake") for h in elan_homes if h]
    for base in (TOOLCHAINS, SCRATCH):
        if os.path.isdir(base):
            candidates += sorted(str(p) for p in base.glob(f"lean-{LEAN_VERSION}-*/bin/lake"))
    for lake in candidates:
        if os.path.isfile(lake) and lake_version_ok(lake, env):
            return lake
    print(f"No Lake for Lean {LEAN_VERSION} found; fetching the pinned official release.",
          flush=True)
    lake = str(bootstrap_toolchain() / "lake")
    if not lake_version_ok(lake, env):
        fail(f"downloaded {lake} does not report Lean version {LEAN_VERSION}")
    return lake


def copy_inputs():
    PROJECT.mkdir(parents=True, exist_ok=True)
    # Only the aggregate module and what it imports; other FloorStudy modules belong to
    # other targets and are not part of this interface check.
    stale = PROJECT / "FloorStudy"
    if stale.is_dir():
        for path in stale.rglob("*.lean"):
            if str(path.relative_to(PROJECT)) not in SOURCES:
                path.unlink()
    for name in SOURCES + PINS:
        data = (ROOT / name).read_bytes()
        dest = PROJECT / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.is_file() or dest.read_bytes() != data:
            dest.write_bytes(data)


def git_head(path, env):
    result = subprocess.run(["git", "-C", str(path), "rev-parse", "HEAD"], env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    return result.stdout.strip() if result.returncode == 0 else None


def fetch_packages(env):
    """Shallow-fetch every manifest package at its pinned revision (Lake accepts these)."""
    manifest = json.loads((PROJECT / "lake-manifest.json").read_text(encoding="utf-8"))
    packages_dir = PROJECT / manifest.get("packagesDir", ".lake/packages")
    for package in manifest["packages"]:
        if package.get("type") != "git":
            fail(f"unsupported package type for {package.get('name')}")
        target = packages_dir / package["name"]
        rev = package["rev"]
        if git_head(target, env) == rev:
            continue
        shutil.rmtree(target, ignore_errors=True)
        target.mkdir(parents=True)
        # The git directory is kept beside the packages (a `.git` file points to it), so
        # no hook templates are copied and nothing is written under a nested `.git/`.
        gitdir = PROJECT / ".lake" / "package-gitdirs" / package["name"]
        shutil.rmtree(gitdir, ignore_errors=True)
        gitdir.parent.mkdir(parents=True, exist_ok=True)
        run(["git", "init", "-q", "--template=", f"--separate-git-dir={gitdir}", "."],
            env, cwd=target)
        run(["git", "remote", "add", "origin", package["url"]], env, cwd=target)
        run(["git", "fetch", "-q", "--depth", "1", "origin", rev], env, cwd=target)
        run(["git", "-c", "advice.detachedHead=false", "checkout", "-q", "FETCH_HEAD"],
            env, cwd=target)
        if git_head(target, env) != rev:
            fail(f"{package['name']} is not at pinned revision {rev}")


def warm_mathlib(lake, env):
    modules = sorted({
        module
        for name in SOURCES
        for module in imports(strip_comments((PROJECT / name).read_text(encoding="utf-8")))
        if module.startswith("Mathlib")
    })
    build = PROJECT / ".lake/packages/mathlib/.lake/build/lib/lean"
    if all((build / (m.replace(".", "/") + ".olean")).is_file() for m in modules):
        return
    try:
        run([lake, "exe", "cache", "get", *modules], env)
    except CheckError:
        print("Mathlib cache for the listed modules unavailable; trying the full cache.",
              flush=True)
        try:
            run([lake, "exe", "cache", "get"], env)
        except CheckError:
            print("Mathlib cache unavailable. Lake will build Mathlib from source.", flush=True)
    shutil.rmtree(env["MATHLIB_CACHE_DIR"], ignore_errors=True)


def check_reports(output, names):
    reports = {}
    for name, dependencies in AXIOM_REPORT.findall(output):
        if name in reports:
            fail(f"duplicate axiom report for {name}")
        reports[name] = {a.strip() for a in dependencies.split(",") if a.strip()}
    missing = [n for n in names if n not in reports]
    if missing:
        fail(f"missing axiom reports (missing theorem?): {missing}")
    extra = sorted(set(reports) - set(names))
    if extra:
        fail(f"unexpected axiom reports: {extra}")
    for name, dependencies in reports.items():
        forbidden = dependencies - ALLOWED_AXIOMS
        if forbidden:
            fail(f"{name} depends on forbidden axioms: {sorted(forbidden)}")
    modules = dict(MODULE_REPORT.findall(output))
    for decl, module in EXPECTED_MODULES.items():
        if modules.get(decl) != module:
            fail(f"{decl} is defined in {modules.get(decl)}, expected {module}")
    return reports


def lean_checks():
    copy_inputs()
    env = dict(os.environ)
    env["MATHLIB_CACHE_DIR"] = str(PROJECT / ".mathlib-cache")
    env.setdefault("GIT_TERMINAL_PROMPT", "0")
    lake = find_lake(env)
    bin_dir = os.path.dirname(os.path.abspath(lake))
    env["PATH"] = os.pathsep.join((bin_dir, env.get("PATH", "")))
    run([lake, "--version"], env)
    fetch_packages(env)
    warm_mathlib(lake, env)
    # Build the aggregate root: Prior, Model and Gas imported together.
    run([lake, "build", "FloorStudy"], env)

    names = ["SignatureSize.full_word_minima",
             *(f"FloorStudy.{name}" for name in EXPORTS), *PROBE_THEOREMS]
    probe = PROJECT / "IntegrationCheck.lean"
    probe.write_text(PROBE + "\n".join(f"#print axioms {name}" for name in names) + "\n",
                     encoding="utf-8")
    output = run([lake, "env", "lean", probe.name], env)
    if re.search(r"\berror\b", output) or "declaration uses 'sorry'" in output:
        fail("probe reported an error or sorry")
    reports = check_reports(output, names)
    print(f"lean: aggregate FloorStudy built with Lean {LEAN_VERSION}; probe elaborated "
          f"{len(PROBE_THEOREMS)} restated theorems; {len(reports)} axiom reports within "
          f"{sorted(ALLOWED_AXIOMS)}; execGas/headlineGas defined only in FloorStudy.Gas",
          flush=True)


def main():
    static_checks()
    lean_checks()
    print("PASS: combined imports, byte projection and minima (2792 @ 2^16, 3000 @ 2^20), "
          "trackGas = headlineGas with exact nearest-even rounding, permitted axioms, "
          "execution gas at H=230 = 80784.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, CheckError, subprocess.SubprocessError) as error:
        print(f"Integration check failed: {error}", flush=True)
        sys.exit(1)
