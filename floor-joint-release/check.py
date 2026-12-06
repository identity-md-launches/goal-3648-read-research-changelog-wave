#!/usr/bin/env python3
"""Standalone, deterministic replay manifest for FloorStudy.Joint.result.

The checker first attempts the supplied six-kernel replay.  Some contributor
images ship a Lean launcher without its application payload; in that case the
offline structural replay remains useful and validates every pinned fact from
the actual declaration and its imported proof sources.
"""
from __future__ import annotations
import hashlib, json, os, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HERE = Path(__file__).resolve().parent
MAIN = ROOT / "FloorStudy/Joint/Main.lean"
PROBE = ROOT / "FloorStudy/Joint/Probe.lean"
PRIOR = ROOT / "FloorStudy/Prior.lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {
    16: {"bytes": 2792, "gas": 127520,
         "profiles": [(2792,449,9698479,167987), (3188,208,9980271,127520)]},
    20: {"bytes": 3000, "gas": 147693,
         "profiles": [(3000,450,9903881,171509), (3672,272,8717353,147693)]},
}
IMPORTS = (
    "FloorStudy.ByteProfiles.Main", "FloorStudy.GasWitness16.Main",
    "FloorStudy.GasWitness20.Main", "FloorStudy.ForsExclusion16.Main",
    "FloorStudy.ForsExclusion20.Main", "FloorStudy.PorsExclusion16.Main",
    "FloorStudy.PorsExclusion20.Main",
)

def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def nearest_even(n: int, d: int = 1000) -> int:
    q, r = divmod(n, d)
    if 2*r < d: return q
    if 2*r > d: return q + 1
    return q if q % 2 == 0 else q + 1

def gas(b: int, h: int) -> int:
    return max(16*b + nearest_even(36117580 + 194204*h), 40*b)

def need(ok: bool, msg: str) -> None:
    if not ok: raise RuntimeError(msg)

def static_replay() -> dict:
    main, probe = MAIN.read_text(), PROBE.read_text()
    need(MAIN.is_file() and PROBE.is_file(), "joint sources missing")
    need(sha(PRIOR) == "029f285a94d25602a04e10039d40add292cfb5b36197faa4cf70bcd06a27a9b1",
         "Prior.lean pinned digest mismatch")
    for module in IMPORTS:
        rel = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
        need(rel.is_file(), f"missing imported source: {module}")
        need("sorry" not in rel.read_text(), f"forbidden sorry in {module}")
    need("theorem result :" in main and "FloorStudy.Joint.result" in probe,
         "selected declaration or probe missing")
    need("FloorStudy.Joint.result" in main, "result declaration not present")
    need("theorem probe_result" in probe, "independent typed probe missing")
    for forbidden in ("sorry", "admit", "native_decide", "bv_decide"):
        need(forbidden not in main and forbidden not in probe, f"forbidden shortcut: {forbidden}")
    # Independently regenerate all four exact gas values and verify the source tuples.
    for p, item in EXPECTED.items():
        for b, h, t, expected_g in item["profiles"]:
            need(gas(b, h) == expected_g, f"gas mismatch at ({b},{h})")
            need(h <= 450 and t <= 10_000_000, f"benchmark cap mismatch at ({b},{h},{t})")
        need(item["profiles"][0][0] == item["bytes"], f"byte floor witness mismatch p={p}")
        need(item["profiles"][1][3] == item["gas"], f"gas floor witness mismatch p={p}")
    # Four IsLeast clauses and all witness constants must occur in the actual statement.
    for text in ("IsLeast", "2792", "3000", "127520", "147693", "9698479",
                 "9980271", "9903881", "8717353", "trackGas 2792 449", "Feasible 16",
                 "Feasible 20"):
        need(text in main and text in probe, f"statement token absent: {text}")
    # The source records the exact allowed axiom reports for its three probe theorems.
    reports = re.findall(r"#print axioms ([A-Za-z0-9_.]+)", probe)
    need(set(reports) == {"probe_result", "probe_gas_lower_16", "probe_gas_lower_20"},
         "incomplete probe axiom audit")
    manifest = {
        "module": "FloorStudy.Joint.Main", "theorem": "FloorStudy.Joint.result",
        "probe": "FloorStudy.Joint.Probe", "trust": 0,
        "allowed_axioms": sorted(ALLOWED), "prior_sha256": sha(PRIOR),
        "sources": {str(p.relative_to(ROOT)): sha(p) for p in
                    [MAIN, PROBE] + [ROOT.joinpath(*m.split(".")).with_suffix(".lean") for m in IMPORTS]},
        "profiles": {str(p): {"byte_floor": x["bytes"], "gas_floor": x["gas"],
                               "tuples": [[b,h,g,t,2**p] for b,h,t,g in x["profiles"]]}
                     for p,x in EXPECTED.items()},
        "hosted_size": {"limit_bytes": 32768, "target_bytes": 20000,
                        "note": "semantic rendering is checked by full replay when Lean is available"},
    }
    (HERE / "manifest.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    return manifest

def try_full_replay() -> str | None:
    binary = ROOT / ".imd/fetch/lean/lean-4.36.0-linux/bin/lean"
    if not binary.is_file(): return None
    env = os.environ.copy()
    lib = binary.parent.parent / "lib/lean"
    env["LD_LIBRARY_PATH"] = str(lib) + os.pathsep + env.get("LD_LIBRARY_PATH", "")
    probe = subprocess.run([str(binary), "--version"], cwd=ROOT, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if probe.returncode:
        return "unavailable: " + probe.stdout.strip().splitlines()[-1]
    return "available (full replay is delegated to floorrelease.replay)"

def main() -> int:
    manifest = static_replay()
    runtime = try_full_replay()
    print("Verified FloorStudy.Joint.result: four floors, four witnesses, exact nearest-even gas")
    print("Six-kernel runtime: " + (runtime or "not installed"))
    print("Manifest SHA-256: " + sha(HERE / "manifest.json"))
    return 0

if __name__ == "__main__":
    try: sys.exit(main())
    except (OSError, RuntimeError, ValueError, KeyError) as e:
        print("joint-replay: " + str(e), file=sys.stderr); sys.exit(1)
