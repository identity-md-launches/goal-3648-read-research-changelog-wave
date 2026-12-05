"""Recreate grouped Lean endpoint data from the q16 certificate.

The generator is not trusted by Lean: every root comparison and every
dominance relation is checked by the kernel. No floating point is used.
Run at repository root, with --check to verify source correspondence.
"""
import argparse
import hashlib
import json
from pathlib import Path
from math import comb

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
CERT = ROOT / "certificates/pors-exclusion/q16/data/q16.json"
CERT_SHA256 = "346f69ea1fc4786c10f22e9c9e16761055f994b37e78b7dd341cd86b7df799da"

def endpoints():
    source = CERT.read_bytes()
    if hashlib.sha256(source).hexdigest() != CERT_SHA256:
        raise ValueError("q16 certificate digest mismatch")
    result = set()
    count = 0
    def visit(nodes, prefix=()):
        nonlocal count
        for lo, hi, reason, *extra in nodes:
            if reason == "split":
                visit(extra[0], prefix + (lo,))
            elif reason == "R":
                count += 1
                k, a, d = prefix
                result.add((d * hi, k, a, extra[0]))
    visit(json.loads(source)["tree"])
    assert count == 15503 and len(result) == 8031
    return sorted(result)

def dominates(top, row):
    return all(x >= y for x, y in zip(top[:3], row[:3]))

def check_root(row):
    h, k, a, r = row
    assert 1 <= r <= 65536 and 0 < h <= 512
    S = 1 << 512
    x = S - (1 << (512-h))
    for _ in range(16):
        x = x*x//S
    n = 0
    for i in range(1, r+1):
        n = (n << h) + comb(65536, i)*comb(min(i, 1 << a)*k,k)
    assert (x*n << 128) > (comb((1 << a)*k,k) << (512+h*r)), row

def lean_row(row):
    return "(" + ", ".join(map(str, row)) + ")"

def generate(rows):
    # First maximize h for each (k,a), breaking ties by the smallest R.
    by_pair = {}
    for r in rows:
        h,k,a,R = r
        old = by_pair.get((k,a))
        if old is None or (h,-R) > (old[0],-old[3]):
            by_pair[k,a] = r
    candidates = sorted(by_pair.values())
    tops = [r for r in candidates if not any(t != r and dominates(t, r) for t in candidates)]
    assigned = {t: [] for t in tops}
    for row in rows:
        top = next(t for t in tops if dominates(t, row))
        assigned[top].append(row)
    for top in tops:
        check_root(top)
    assert sum(map(len, assigned.values())) == len(rows)
    files = {}
    # Chunk data and checks to keep reduction local.
    chunks = [tops[i:i+10] for i in range(0, len(tops), 10)]
    for i, chunk in enumerate(chunks):
        src = ["import FloorStudy.RiskLower16.Groups", "", "namespace FloorStudy.RiskLower16",
               "set_option maxRecDepth 4096", "set_option maxHeartbeats 0", ""]
        for j, top in enumerate(chunk):
            name = f"g{i:02d}_{j}"
            src += [f"def {name} : Group := ⟨{lean_row(top)}, ["]
            members = assigned[top]
            src += ["  " + ", ".join(map(lean_row, members[b:b+5])) +
                    ("," if b+5<len(members) else "") for b in range(0,len(members),5)]
            src += ["]⟩", f"theorem {name}_valid : groupValid {name} = true := by decide +kernel", ""]
        names = [f"g{i:02d}_{j}" for j in range(len(chunk))]
        src += [f"def chunk{i:02d} : List Group := [{', '.join(names)}]",
                f"theorem chunk{i:02d}_valid : (chunk{i:02d}).all groupValid = true := by",
                "  simp only [chunk"+f"{i:02d}"+", List.all_cons, List.all_nil, "+
                ", ".join(n+"_valid" for n in names)+", Bool.true_and]", "",
                "end FloorStudy.RiskLower16", ""]
        files[f"Chunk{i:02d}.lean"] = "\n".join(src)
    names = [f"chunk{i:02d}" for i in range(len(chunks))]
    src = [f"import FloorStudy.RiskLower16.Chunk{i:02d}" for i in range(len(chunks))]
    src += ["", "namespace FloorStudy.RiskLower16",
            "open _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa",
            "", "def groups : List Group := " + " ++ ".join(names),
            "theorem groups_valid : groups.all groupValid = true := by",
            "  simp only [groups, List.all_append, " +
            ", ".join(n+"_valid" for n in names) + ", Bool.true_and]", "",
            "def covered (h k a : ℕ) : Bool := groups.any (fun g => dominates g.top (h,k,a,0))",
            "theorem covered_sound {h k a : ℕ} (hk : 0 < k) (hv : covered h k a = true) :",
            "    1/(2:ℚ)^128 < PorsOrder.expectation 16 h k a := by",
            "  obtain ⟨g, hg, hd⟩ := List.any_eq_true.mp hv",
            "  have hvalid := Bool.and_eq_true_iff.mp (List.all_eq_true.mp groups_valid g hg)",
            "  exact dominated_rejection g.top (h,k,a,0) hk hvalid.1 hd", "",
            "def endpoints : List Row := groups.flatMap Group.members",
            "theorem endpoint_sound (row : Row) (hm : row ∈ endpoints) (hk : 0 < row.2.1) :",
            "    1/(2:ℚ)^128 < PorsOrder.expectation 16 row.1 row.2.1 row.2.2.1 := by",
            "  obtain ⟨g,hg,hr⟩ := List.mem_flatMap.mp hm",
            "  exact group_sound g (List.all_eq_true.mp groups_valid g hg) row hr hk", "",
            "end FloorStudy.RiskLower16", ""]
    files["Endpoints.lean"] = "\n".join(src)
    return files, len(tops)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    rows = endpoints()
    files, roots = generate(rows)
    for name, source in files.items():
        path = OUT / name
        if args.check:
            assert path.read_text() == source, name
        else:
            path.write_text(source)
    print(f"{len(rows)} distinct endpoints, {roots} maximal roots, {len(files)-1} chunks")

if __name__ == "__main__":
    main()
