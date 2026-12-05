"""Recreate the grouped Lean endpoint data for the q20 PORS+FP risk rejections.

Not trusted by Lean: every root comparison and every dominance relation is
re-checked by the kernel (`decide +kernel`). No floating point is used.
Run from the repository root; --check verifies the committed files match.

Endpoints read from certificates/pors-exclusion/q20/data/certificate.json:
  [k,a,"risk",H]        -> endpoint (H,k,a): every h <= H is rejected
  [k,a,"split",h0,...]  -> endpoint (h0-1,k,a) when h0 >= 2: every h < h0 rejected
For each endpoint the generator looks for a replacement row (H',k,a,R) with
H' >= h whose exact integer head comparison (r = 1..R) already succeeds; the
row then rejects the endpoint through PorsOrder.risk_antitone. Replacement rows
are reduced to their componentwise-maximal elements (tops).
"""
import argparse
import hashlib
import json
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
CERT = ROOT / "certificates/pors-exclusion/q20/data/certificate.json"
CERT_SHA256 = "bc4ca5b9c9f75b32de1f698e6f4c316c036e6f03fe3db27ee34b9d105f9a8f40"
P = 20
Q = 1 << P
SC = 1024          # scale exponent of the dyadic lower bound on (1-2^-h)^q
HMAX = 160         # largest replacement height tried
NS = "FloorStudy.RiskLower20"


def cert_rows():
    raw = CERT.read_bytes()
    if hashlib.sha256(raw).hexdigest() != CERT_SHA256:
        raise ValueError("q20 certificate digest mismatch")
    risk, split = [], []
    for row in json.loads(raw)["ka"]:
        k, a, why = row[:3]
        if why == "risk":
            risk.append((k, a, row[3]))
        elif why == "split" and row[3] >= 2:
            split.append((k, a, row[3]))
    assert len(risk) == 136 and len(split) == 386, (len(risk), len(split))
    return risk, split


def qlow(h):
    S = 1 << SC
    x = S - (1 << (SC - h))
    for _ in range(P):
        x = x * x // S
    return x


def min_r(H, k, a, rcap):
    """Least R <= rcap whose head comparison succeeds, else None."""
    x = qlow(H)
    if x == 0:
        return None
    den = comb((1 << a) * k, k)
    n, cq = 0, 1
    for i in range(1, rcap + 1):
        cq = cq * (Q - i + 1) // i
        n = (n << H) + cq * comb(min(i, 1 << a) * k, k)
        if (x * n << 128) > (den << (SC + H * i)):
            return i
    return None


def check_root(row):
    """Independent restatement of the Lean `valid` comparison."""
    h, k, a, r = row
    assert 1 <= r <= Q and 0 < h <= SC
    n = 0
    for i in range(1, r + 1):
        n = (n << h) + comb(Q, i) * comb(min(i, 1 << a) * k, k)
    assert (qlow(h) * n << 128) > (comb((1 << a) * k, k) << (SC + h * r)), row


def replacement(e):
    h, k, a = e
    for H in range(max(HMAX, h), h - 1, -1):
        R = min_r(H, k, a, 40)
        if R:
            return (H, k, a, R)
    for H in range(h + 12, h - 1, -1):
        R = min_r(H, k, a, 1500)
        if R:
            return (H, k, a, R)
    raise ValueError(f"no replacement row for endpoint {e}")


def dom(top, e):
    return all(x >= y for x, y in zip(top[:3], e[:3]))


def lr(row):
    return "(" + ", ".join(map(str, row)) + ")"


def wrap(items, per=6):
    lines = []
    for b in range(0, len(items), per):
        lines.append("  " + ", ".join(map(lr, items[b:b + per])) + ("," if b + per < len(items) else ""))
    return lines


def generate():
    risk, split = cert_rows()
    ends = sorted({(H, k, a) for k, a, H in risk} | {(h0 - 1, k, a) for k, a, h0 in split})
    reps = sorted({replacement(e) for e in ends})
    tops = [r for r in reps if not any(t != r and dom(t, r) for t in reps)]
    assigned = {t: [] for t in tops}
    for e in ends:
        assigned[next(t for t in tops if dom(t, e))].append(e)
    for t in tops:
        check_root(t)
    tops = [t for t in tops if assigned[t]]
    files = {}
    chunks = [tops[i:i + 12] for i in range(0, len(tops), 12)]
    for i, chunk in enumerate(chunks):
        src = [f"import {NS}.Groups", "", f"namespace {NS}",
               "set_option maxRecDepth 8192", "set_option maxHeartbeats 0", ""]
        names = []
        for j, top in enumerate(chunk):
            name = f"g{i:02d}_{j:02d}"
            names.append(name)
            src += [f"def {name} : Group := ⟨{lr(top)}, ["] + wrap(assigned[top]) + ["]⟩",
                    f"theorem {name}_valid : groupValid {name} = true := by decide +kernel", ""]
        src += [f"def chunk{i:02d} : List Group := [{', '.join(names)}]",
                f"theorem chunk{i:02d}_valid : (chunk{i:02d}).all groupValid = true := by",
                f"  simp only [chunk{i:02d}, List.all_cons, List.all_nil, " +
                ", ".join(n + "_valid" for n in names) + ", Bool.true_and]", "",
                f"end {NS}", ""]
        files[f"Chunk{i:02d}.lean"] = "\n".join(src)
    cn = [f"chunk{i:02d}" for i in range(len(chunks))]
    src = [f"import {NS}.Chunk{i:02d}" for i in range(len(chunks))]
    src += ["", f"namespace {NS}", "",
            "/-- All kernel-checked groups (replacement row and the certificate endpoints it covers). -/",
            "def groups : List Group := " + " ++ ".join(cn), "",
            "theorem groups_valid : groups.all groupValid = true := by",
            "  simp only [groups, List.all_append, " + ", ".join(n + "_valid" for n in cn) +
            ", Bool.true_and]", "",
            "/-- Certificate `risk` rows (k, a, h_reach): every h ≤ h_reach is rejected. -/",
            "def riskRows : List (ℕ × ℕ × ℕ) := ["] + wrap(risk) + ["]", "",
            "/-- Certificate `split` rows (k, a, h0) with h0 ≥ 2: every h < h0 is rejected. -/",
            "def splitRows : List (ℕ × ℕ × ℕ) := ["] + wrap(split) + ["]", "",
            f"end {NS}", ""]
    files["Data.lean"] = "\n".join(src)
    return files, len(ends), len(tops), len(chunks)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    files, ne, nt, nc = generate()
    for name, source in files.items():
        path = OUT / name
        if args.check:
            assert path.read_text() == source, name
        else:
            path.write_text(source)
    print(f"{ne} distinct endpoints, {nt} replacement roots, {nc} chunks")


if __name__ == "__main__":
    main()
