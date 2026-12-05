# PORS+FP strict gas exclusion at q_s = 2^16: argument, schema, Lean interface

## Claim (study predicate, not a security reduction)

For p = 16, there is no tuple `(d,u,k,a,w,l,s,m)` with `FloorStudy.PorsAdmissible 16 d u k a w l s m`
(FloorStudy/Model.lean) and `trackGas (porsBytes d u k m l) (porsVerifier d u k m w l s) < 127520`.

The domain is every d,u ≥ 1 with h = d·u, every k,a ≥ 1, every integer radix w ≥ 2, every length l ≥ 1
with w^l ≥ 2^128, every s with a nonempty target-sum layer, and every m allowed by the exact Octopus
chooser `PorsModel.choice (PorsModel.tree k a)`. The digests are 16 bytes. Caps are signing ≤ 10,000,000
and raw H ≤ 450. G = max(16B + round_even((36117580+194204H)/1000), 40B) uses **raw H**. The calibrated
Sage count `porsOps = H + m + 5⌈log₂(k2^a)⌉ + 26` (Model.lean `porsOps_eq`) and the long Sage decimals
are a different metric and are not used here. The model keeps the prior's floor-length limitation: it
is the full-word WOTS+C model with uniform independent digit grinding (M2) and exactly one Octopus tree
shape (M5). Neither is a statement about other encodings. The theorem characterises the EF study's
predicate, not a full security reduction.

This certificate is the PORS half of a G* lower bound at 2^16. The FORS+C half is
`certificates/fors-exclusion` (same cut). The cut is tight. `check.py` recomputes that the attainment
witness (d,u,k,a,w,l,s) = (1,14,9,17,5,56,160) has exact `choice` at m = 118 and not at m = 117,
with G(3188, 208) = 127520. Its risk and full admissibility belong to the attainment/witness
targets and are not re-proved here.

## Finite reduction of the unbounded domain

Write b = (k−1)a −ℕ 22. Every implication below is from the Lean definitions:

1. **Bytes.** G ≥ 40B, so G < 127520 ⇒ B ≤ 3187 =: Bmax, with B = 32+16(k+m)+d(16(l+u)+4).
2. **Chooser range.** `choice` ⇒ b ≤ m ≤ b+19 and count(T,k,b) > 0. The count of k-subsets is
   monotone in its bound, so cost(T,k,a,m) = ⌈C(k2^a,k)/count(T,k,m)⌉ is defined and ≥ 1 (`PorsModel.pos`).
3. **Signing.** signer = d(2^u(lw+2)−1+att) + 3k2^a − 1 + 2·cost. Here att ≥ 1. Also att ≥ w
   (`radix_le_attempts`) and att ≥ ⌈w^l / C(D+l−1,l−1)⌉ with D = (w−1)l − s (`PorsRadix.layer_bound`,
   ceiling division). The binomial is monotone in D. Finally lw ≥ 243 (`capacity_chain`).
4. **Gas/verifier.** H = 1+k+m+d(D+2)+du is increasing in D, and execGas is monotone. So
   D ≤ Dmax(k,d,u,m,l) := ⌊(Hcap(B) − 1 − k − m − du)/d⌋ − 2, where Hcap(B) is the largest
   H ≤ 450 with 16B + execGas(H) < 127520.
5. **Risk.** `PorsOrder.risk_antitone`: expectation(16,h,k,a) is antitone in h, k and a. A certified
   exceedance at (h,k,a) therefore rejects every h' ≤ h at that (k,a).
6. **Layer.** The layer is nonempty ⇒ s ≤ (w−1)l. Capacity w^l ≥ 2^128.

From these, k ≤ 194, a ≤ 21, d ≤ 87, u ≤ 15 and l ≤ 197. For each l, w is bounded by a
monotone signing tail. The certificate encodes this as interval tails, so no grid restriction is used.

## Certificate schema (`data/q16.json`)

`{"schema":"pors-exclusion-q16/v1","claim","constants","order":["k","a","d","u","m","l","w","s"],
"reason_counts","feasible_below_cut":[...],"tree":[node...]}` with node = `[lo, hi|null, reason, extra?]`.
Each level's nodes must partition [min, ∞) exactly. The minimum is 1 for k,a,d,u,l, 2 for w and 0 for
m,s. `split` nodes have lo = hi and their children are the next level. `data/manifest.json` records the
SHA-256 and size of `q16.json`, the reason counts, and the number of feasible survivors.

Notation in the reasons below: b = chooser start, B(·) = bytes, Hmin = 1+k+m+2d+du (D = 0),
SLB = d(2^u(lw+2)−1+max(w,⌈w^l/C(Dmax+l−1,l−1)⌉)) + 3k2^a − 1 + 2·cost(m).

| level | reason | condition checked (at) | why it covers the interval |
|---|---|---|---|
| k | B | 32+16k+36 > Bmax (lo) | B ≥ 32+16k+36 (m ≥ 0; d,u,l ≥ 1), increasing in k |
| a | S | 3k2^a+1+490 > 10^7 (lo) | signer ≥ that (d=u=1, lw+2 ≥ 245, att, cost ≥ 1), increasing in a |
| a | B | 32+16(k+b)+36 > Bmax (lo) | b is nondecreasing in a |
| a | C | count(T(k,a),k,b) = 0 (each a) | choice needs a positive count at b |
| d | B | 32+16(k+b)+36d > Bmax (lo) | increasing in d |
| u | R | lower bound of expectation(16,d·hi,k,a) > 2^−128 with stored R terms (hi) | antitone in h = du |
| u | B | 32+16(k+b)+d(16(1+u)+4) > Bmax (lo) | increasing in u |
| u | S | 245·d2^u + 3k2^a + 1 > 10^7 (lo) | increasing in u |
| u | U | no l ≤ L:=⌊10^7/(d2^u)⌋−2 has ⌊L/l⌋ ≥ 2 and ⌊L/l⌋^l ≥ 2^128, or with the least such l, Hmin(m=b) > 450 or G(B(m=b,l), Hmin) ≥ 127520 (lo) | lw ≤ L is forced by signing; the least feasible l is nondecreasing in u; B and Hmin are increasing |
| m | M | interval below b or above b+19 | chooser range |
| m | B | 32+16(k+m)+d(16(1+u)+4) > Bmax (lo) | increasing in m |
| l | G | Hmin > 450 or G(B(l),Hmin) ≥ 127520 (lo) | B is increasing in l and H ≥ Hmin |
| l | W | for every l in the interval, Dmax < 0 or SLB(w = least full radix) > 10^7 | SLB is increasing in w; smaller w fails capacity |
| w | K | hi^l < 2^128 (hi) | capacity |
| w | S | lo^l ≥ 2^128, Dmax ≥ 0, SLB(lo) > 10^7 (lo) | SLB is increasing in w (tail to ∞) |
| s | E | lo > (w−1)l | empty layer |
| s | G | (w−1)l − hi > Dmax (hi) | D is decreasing in s |
| s | X | exact signer > 10^7 for every s in the interval | exact |
| s | O | exact `choice` false for every s in the interval | exact chooser (accepts/forced 20th) |
| s | F | must equal an entry of `feasible_below_cut`, which is re-verified as fully admissible | |

**Risk lower bound (R).** Let p = 2^−h, A = 2^a and q = 2^16. Then expectation =
Σ_r C(q,r)p^r(1−p)^{q−r}·C(min(r,A)k,k)/C(Ak,k) (`PorsOrder.normalized`). All terms are ≥ 0, and
(1−p)^{q−r} ≥ (1−p)^q ≥ x/2^512, where x comes from 16 floor-rounded fixed-point squarings of
2^512−2^{512−h}. The check is `x·N·2^128 > C(Ak,k)·2^{512+hR}` with
N = Σ_{r=1}^{R} C(q,r)2^{h(R−r)}C(min(r,A)k,k). This is exact integer arithmetic with directed
rounding only.

**Risk upper bound (feasible points only).** This bound uses the exact head
Σ_{r≤R} C(q,r)(2^h−1)^{q−r}C(min(r,A)k,k)/(C(Ak,k)2^{hq}) plus a tail ≤ mass(R+1)/(1−ρ), where
ρ = q/((R+2)(2^h−1)) ≥ mass(r+1)/mass(r) for r ≥ R+1, and clip ≤ 1.

## Outcome (recomputed by `check.py`)

There are 0 feasible survivors. Reason counts: B 5099, C 113, E 10, G 15882, K 10, M 1585, O 1,
R 15503, S 1149, U 12712, W 15878, X 10, split 35632. The single `O` leaf is
(k,a,d,u,m,l,w,s) = (9,17,1,14,117,56,5,158). It passes every size, gas, signing and verifier
condition, and it is rejected only because the exact chooser does not select m = 117 there.

## Source correspondence

- `PorsRadix.bytes/verifier/signer/attempts/layer`: Prior.lean 2969-3025. Study: costs.sage:430-470,
  641-700 and 509-640.
- `PorsModel.grow/tree/cost/accepts/choice`: Prior.lean 3329-3356. `TermPors.binom/th/gas`:
  3108-3117. `PorsCdf.count`: 2856-2860. `PorsOctopus.choices`: 2576-2583. Study: costs.sage:350-363,
  381-388 and 472-508. Its PMF tree differs from the Lean tree. This certificate follows Lean.
- `PorsOrder.expectation/clip`: Prior.lean 2436-2485. Study: security.sage:82-100.
- `trackGas/execGas`: Model.lean. Study: costs.sage:110-165. The short decimals 36117.58 and
  194.204 follow the task.

`check.py` verifies the SHA-256 of Prior.lean and the presence of 10 definition fragments. Offline
excerpts are in `vendor/PriorDefs.lean.txt`.

**Credit.** The reduction strategy is due to Hrishikesh Huilgolkar's pinned prior search:
`hrishikeshio/post-quantum-signatures@7022c7f9` (certificates/all-radix-gas/pors) and its audit
module @4e894ef3. These are vendored byte-identical in `vendor/`, with hashes in `SHA256SUMS`, and are
not executed. Their formulas were checked against Lean and agree, except on three points:

- (i) The prior skips (k−1)a < 22. Lean truncates b to 0 instead. Here that case is covered by
  reason C, or by a positive count where one exists.
- (ii) The prior's Octopus PMF tree is not `PorsModel.tree`.
- (iii) The prior uses the study risk routines, not the Lean `expectation` directly.

## Lean translation interface (proposed, not built)

```lean
namespace FloorStudy.PorsExclusion16
/-- certificate node, decoded from data/q16.json -/
inductive Reason | B | S | C | R (terms : ℕ) | U | M | G | W | K | E | X | O | split (kids : List Node)
structure Node where lo : ℕ; hi : Option ℕ; reason : Reason
def Valid : (level : Fin 8) → Ctx → List Node → Bool   -- the checker, as a computable function
theorem valid_sound (ns) : Valid 0 ∅ ns = true →
  ∀ d u k a w l s m, PorsAdmissible 16 d u k a w l s m →
    127520 ≤ trackGas (porsBytes d u k m l) (porsVerifier d u k m w l s)
theorem pors_exclusion_16 : ∀ d u k a w l s m, PorsAdmissible 16 d u k a w l s m →
    127520 ≤ trackGas (porsBytes d u k m l) (porsVerifier d u k m w l s) :=
  valid_sound cert (by decide)  -- needs kernel-feasible evaluation; `native_decide` is forbidden
```

## Remaining nonformal steps (obligations)

1. Lean `valid_sound`: proofs that partitions cover, and the per-reason soundness lemmas listed in
   the table. These use `layer_bound`, `radix_le_attempts`, `capacity_chain`, `risk_antitone`,
   `PorsModel.pos`, count monotonicity, and execGas monotonicity.
2. Lean equality of `Fintype.card (layer w l s)` with the inclusion–exclusion sum. Python only checks
   this by brute force on small cases.
3. Lean equality of the Kronecker-packed generating-polynomial count with `PorsCdf.count`. Python
   brute-forces k ≤ 5, a ≤ 2 against the literal `choices` list.
4. Soundness of the directed fixed-point bound on (1−p)^q, and of the binomial-mass truncation.
5. Kernel evaluation of a 1.5 MB certificate within `decide` limits. This may need a reflective
   checker over ℕ and splitting by k. It has not been attempted.
6. For q_s = 2^16 only: the 2^20 certificate is a sibling target.
