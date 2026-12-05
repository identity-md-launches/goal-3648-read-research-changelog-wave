#!/usr/bin/env python3
"""Generate the checked q16 PORS+FP gas-exclusion data modules.

Run from the repository root:  python3 -B FloorStudy/PorsExclusion16/generate.py
It loads the arithmetic of certificates/pors-exclusion/q16/check.py (without
writing bytecode), reads data/q16.json, verifies its SHA-256, and emits the
Lean data modules of this directory. Every emitted fact is re-checked by the
Lean kernel; this script is only a data producer.
"""
import hashlib
import importlib.util
import json
import re
import sys
from math import comb
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CERT = ROOT / "certificates/pors-exclusion/q16"
CERT_SHA = "346f69ea1fc4786c10f22e9c9e16761055f994b37e78b7dd341cd86b7df799da"

spec = importlib.util.spec_from_file_location("q16check", CERT / "check.py")
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)

CUT, CAP = 127520, 10_000_000
KMAX, AMAX, DMAX, UMAX, LMIN, LMAX = 176, 21, 9, 15, 19, 194
NS = "FloorStudy.PorsExclusion16"


def start(k, a):
    return C.bstart(k, a)


def gas_base(d, u, k, a, l):
    b = start(k, a)
    return C.G(C.nbytes(d, u, k, b, l), 1 + k + b + 2 * d + d * u)


def gas_at(d, u, k, a, l, D):
    b = start(k, a)
    return C.G(C.nbytes(d, u, k, b, l), 1 + k + b + d * (D + 2) + d * u)


def min_signing(d, u, k, a):
    return d * ((1 << u) * 245 - 1 + 2) + (3 * (k << a) - 1) + 2


def slb(d, u, k, a, l, Cc, w):
    return d * ((1 << u) * (l * w + 2) - 1 + max(w, (w ** l + Cc - 1) // Cc)) + (3 * (k << a) - 1) + 2


def compbound(D, l):
    return comb(D + l - 1, l - 1)


def min_radix(l):
    return C.least_full_radix(l)


def ceil_attempts(w, l, D):
    c = C.card(w, l, D)
    return (w ** l + c - 1) // c if c else 0


def load_tops():
    tops = []
    pat = re.compile(r"Group := ⟨\((\d+), (\d+), (\d+), (\d+)\)")
    for f in sorted((ROOT / "FloorStudy/RiskLower16").glob("Chunk*.lean")):
        for m in pat.finditer(f.read_text()):
            tops.append(tuple(int(x) for x in m.groups()))
    return tops


TOPS = load_tops()


def covered(h, k, a):
    return any(h <= H and k <= K and a <= A for (H, K, A, _) in TOPS)


def count_at(k, a, m):
    return C.cdf(k, a, m)[m]


def fast_attempts(k, a, m):
    c = count_at(k, a, m)
    return (comb(k << a, k) + c - 1) // c if c else 0


def fast_accept(d, u, k, a, w, l, att, j):
    c = count_at(k, a, j)
    if c == 0:
        return False
    tg = 42 * (d * ((1 << u) * (l * w + 2) - 1 + att)) + (C.th(l) - 42) * (d << u)
    return 100 * (tg + 42 * (3 * (k << a) - 1) + 96 * fast_attempts(k, a, j)) < \
        111 * (tg + 42 * (k - 1) * (3 * (1 << a) - 1) + C.th(k - 1) + 96 * (1 << a))


def build():
    raw = (CERT / "data/q16.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != CERT_SHA:
        raise SystemExit("q16.json SHA-256 mismatch")
    cert = json.loads(raw)
    pairs = []
    for k in range(1, KMAX + 1):
        for a in range(1, AMAX + 1):
            b = start(k, a)
            if gas_base(1, 1, k, a, LMIN) >= CUT:
                pairs.append((k, a, 0, 0, 0)); continue
            if min_signing(1, 1, k, a) > CAP:
                pairs.append((k, a, 1, 0, 0)); continue
            if count_at(k, a, b) == 0:
                pairs.append((k, a, 2, 0, 0)); continue
            H = 0
            while H + 1 <= DMAX * UMAX and covered(H + 1, k, a):
                H += 1
            okH = H > 0
            if okH and all(d * u <= H or gas_base(d, u, k, a, LMIN) >= CUT
                           for d in range(1, DMAX + 1) for u in range(1, UMAX + 1)):
                pairs.append((k, a, 3, H, 0)); continue
            dcap = 0
            while gas_base(dcap + 1, 1, k, a, LMIN) < CUT:
                dcap += 1
            pairs.append((k, a, 4, H + 1 if okH else 0, dcap))
    shapes = []
    for (k, a, r, h0, _) in pairs:
        if r != 4:
            continue
        for d in range(1, DMAX + 1):
            for u in range(1, UMAX + 1):
                if h0 <= d * u and min_signing(d, u, k, a) <= CAP and gas_base(d, u, k, a, LMIN) < CUT:
                    shapes.append((k, a, d, u))
    lengths, radixes, leaves = [], [], []
    for (k, a, d, u) in shapes:
        for l in range(LMIN, LMAX + 1):
            if gas_at(d, u, k, a, l, 0) >= CUT:
                continue
            Dm = 0
            while gas_at(d, u, k, a, l, Dm + 1) < CUT:
                Dm += 1
            w = min_radix(l)
            if slb(d, u, k, a, l, compbound(Dm, l), w) > CAP:
                lengths.append((k, a, d, u, l, Dm, 0)); continue
            lengths.append((k, a, d, u, l, Dm, 1))
            assert slb(d, u, k, a, l, compbound(Dm, l), w + 1) > CAP
            me = next(D for D in range(Dm, -1, -1) if slb(d, u, k, a, l, compbound(D, l), w) > CAP)
            assert me < Dm and Dm <= (w - 1) * l
            radixes.append((k, a, d, u, l, w, me, Dm))
            b = start(k, a)
            for D in range(me + 1, Dm + 1):
                att = ceil_attempts(w, l, D)
                smin = d * ((1 << u) * (l * w + 2) - 1 + att) + (3 * (k << a) - 1) + 2
                if smin > CAP:
                    leaves.append((k, a, d, u, l, w, D, 0, 0, att)); continue
                m = next(j for j in range(b, b + 20) if fast_accept(d, u, k, a, w, l, att, j))
                g = C.G(C.nbytes(d, u, k, m, l), 1 + k + m + d * (D + 2) + d * u)
                sg = d * ((1 << u) * (l * w + 2) - 1 + att) + (3 * (k << a) - 1) + 2 * fast_attempts(k, a, m)
                assert g >= CUT or sg > CAP, (k, a, d, u, l, w, D, m, g, sg)
                leaves.append((k, a, d, u, l, w, D, 1, m, att))
    # Cross-check with the pinned certificate: its single exact-chooser leaf
    # (k,a,d,u,m,l,w,s) = (9,17,1,14,117,56,5,158) is an exact chooser leaf here
    # whose first accepted cutoff lies above 117, so the cutoff 117 is rejected
    # by the chooser (every cutoff from the start up to the chosen one fails).
    for r in leaves:
        if r[7] == 1:
            k, a, d, u, l, w, D, _, m, _ = r
            assert C.choice(d, u, k, a, w, l, (w - 1) * l - D, m), r
    o = (9, 17, 1, 14, 56, 5, 4 * 56 - 158)
    hit = [r for r in leaves if r[:7] == o]
    assert hit and hit[0][7] == 1 and hit[0][8] > 117, hit
    assert cert["reason_counts"]["O"] == 1 and cert["feasible_below_cut"] == []
    return pairs, shapes, lengths, radixes, leaves


def tup(r):
    return "(" + ", ".join(map(str, r)) + ")"


def anon(r):
    return "⟨" + ", ".join(map(str, r)) + "⟩"


def fill(fname, name, rows, fmt):
    path = HERE / fname
    text = path.read_text()
    body = ",\n".join("  " + fmt(r) for r in rows)
    pat = re.compile(r"(def " + name + r" : List [^\n]*:= \[)\n.*?\n?\]", re.S)
    new, n = pat.subn(lambda m: m.group(1) + "\n" + body + "\n]", text, count=1)
    assert n == 1, (fname, name)
    path.write_text(new)


def main():
    pairs, shapes, lengths, radixes, leaves = build()
    sel = lambda r: [p for p in pairs if p[2] == r]
    fill("PairData.lean", "pairRows", pairs, anon)
    fill("GasRows.lean", "gasRows", [p[:2] for p in sel(0)], tup)
    fill("SignRows.lean", "signRows", [p[:2] for p in sel(1)], tup)
    fill("Chooser.lean", "emptyRows", [p[:2] for p in sel(2)], tup)
    fill("RiskRows.lean", "certificateRiskRows", [p[:2] + (p[3],) for p in sel(3)], tup)
    fill("RiskRows.lean", "certificateSplitRows", [p[:2] + (p[3],) for p in sel(4)], tup)
    fill("ShapeData.lean", "lengthShapes", shapes, tup)
    n = len(lengths); c1, c2 = n // 3, 2 * n // 3
    fill("LengthLow.lean", "lengthLowRows", lengths[:c1], anon)
    fill("LengthMid.lean", "lengthMidRows", lengths[c1:c2], anon)
    fill("LengthHigh.lean", "lengthHighRows", lengths[c2:], anon)
    fill("RadixData.lean", "radixRows", radixes, anon)
    fill("LeafData.lean", "leafRows", leaves, anon)
    fill("Radices.lean", "radixTable", [], str)
    path = HERE / "Radices.lean"
    path.write_text(path.read_text().replace("radixTable : List ℕ := [\n\n]",
        "radixTable : List ℕ := [\n" + ", ".join(str(min_radix(l)) for l in range(LMIN, LMAX + 1)) + "\n]"))
    from collections import Counter
    print("pairs", len(pairs), dict(Counter(p[2] for p in pairs)), "shapes", len(shapes),
          "lengths", n, "radix", len(radixes), "leaves", len(leaves),
          "exact", sum(1 for r in leaves if r[7] == 1))


if __name__ == "__main__":
    main()
