# PORS+FP strict exclusion, q_s = 2^20: no point with G < 147,693

**Claim (certificate, not a Lean theorem).** In the study model `FloorStudy.PorsAdmissible 20 d u k a w l s m`
(FloorStudy/Model.lean, built on the credited prior proof FloorStudy/Prior.lean by
**Hrishikesh Huilgolkar (@hrishikeshio)**), no admissible PORS+FP tuple has
`G = max(16B + round_even((36117580 + 194204 H)/1000), 40B) < 147693`, where B are signature bytes
and H is the **raw** verifier hash count. Hence every such point has B > 3692 or G ≥ 147693.
The bound is tight: the prior witness (h=26, d=2, u=13, k=9, a=14, w=6, l=50, S=180, m=92) has
B=3672, H=272, G=147693, signing 8,717,353 (replayed as a positive control).
This is the PORS half only; the FORS+C half is `certificates/fors-exclusion/`. The theorem
characterises the study's predicate, not a full security reduction.

## Files

| file | role |
|---|---|
| `generate.py` | deterministic stdlib generator → `data/certificate.json`, `data/MANIFEST.json` |
| `check.py` | independent replay (does not import `generate.py`); exit 0 iff everything checks |
| `data/certificate.json` | covering intervals with rejection reasons (schema below) |
| `data/MANIFEST.json` | sha256, byte length and recomputed counts of the certificate |
| `sources.json` | pinned sources and their SHA-256 |

Replay and regeneration (Python ≥ 3.10, stdlib only, offline, ~30 s / ~90 s):

```sh
python3 -B certificates/pors-exclusion/q20/check.py
python3 -B certificates/pors-exclusion/q20/generate.py --output-dir test/scratch/pors20
cmp test/scratch/pors20/certificate.json certificates/pors-exclusion/q20/data/certificate.json
```

No dependency sources are needed: both scripts are self-contained (no Sage, no prior scripts imported).
The prior files used for cross-checking are pinned by hash in `sources.json`.

## Domain (stated explicitly)

q_s = 2^20; 16-byte digests; all integers d ≥ 1, u ≥ 1 with h = d·u; k ≥ 1; a ≥ 1; every integer radix
w ≥ 2; every length l ≥ 1 with w^l ≥ 2^128 (full word); every digit sum s with a nonempty target-sum
layer (0 ≤ s ≤ (w−1)l; deficit D = (w−1)l − s); m given by the exact supported Octopus chooser
`PorsModel.choice (PorsModel.tree k a)` (b = (k−1)a ∸ 22, requires count(T,k,b) > 0, first m in
[b, b+18] passing the study's strict 100/111 gas-ratio test, else b+19). Caps: expected signing ≤ 10,000,000,
raw H ≤ 450. Risk predicate: `PorsOrder.expectation 20 h k a ≤ 2^-128` (exact clipped binomial occupancy).
Formulas (Prior.lean `PorsRadix`, `PorsModel`, `TermPors`):

* B = 32 + 16(k+m) + d(16(l+u)+4)
* H = 1 + k + m + d(D+2) + d·u
* signing = d(2^u(lw+2) − 1 + attempts) + 3k·2^a − 1 + 2·cost,
  attempts = ⌈w^l / N(w,l,s)⌉, cost = ⌈C(k2^a,k) / count(T,k,m)⌉

**Calibrated vs raw.** The headline uses the short decimals 36117.58/194.204 applied to raw H. The Sage
`estimate_contract_verify_gas` uses calibrated ops = H + m + 5⌈log₂(k2^a)⌉ + 26 and longer floats; that
metric is *not* what is excluded here (it only increases G, so the exclusion also holds for it, but
that is a remark, not checked).

**Floor-length limitation (retained).** The model allows every full-capacity length l (not only the
study's floor-log length); the study's literal helper uses the smallest l. Uniform independent digit
grinding is assumed (M2).

## Unbounded-to-finite reduction (section 2; numeric side conditions checked by `check.py`)

Every reason below is a lower bound on B, H or signing that is monotone in the coordinate it closes.
Throughout m ≥ b (chooser) lower-bounds B and H, and cost ≥ 1 lower-bounds signing (count(T,k,m) ≤ C(k2^a,k),
count > 0 by the chooser, so cost ≥ 1).

1. **G < 147693 ⇒ 40B ≤ 147692 ⇒ B ≤ 3692**, and 16B + exec(H) ≤ 147692, H ≤ 450.
2. **short length**: lw ≤ signing ≤ 10^7, so w ≤ ⌊10^7/l⌋; for l ≤ 6, ⌊10^7/l⌋^l < 2^128. Hence l ≥ 7.
3. **capacity chain** (Prior.lean `capacity_chain`): w^l ≥ 2^128, w ≥ 2 ⇒ lw ≥ 243.
4. **height**: attempts ≥ w ≥ 2 (N ≤ w^(l−1), the last digit is determined), so signing ≥
   2^u·245 − 1 + 2 + 3·2 − 1 + 2; u ≥ 16 exceeds 10^7. **width**: 3k2^a − 1 > 10^7 for a ≥ 22.
5. **k cutoff**: k > kmax = 220 gives B ≥ 32 + 16k + 132 > 3692.
6. **d cutoff** per (k,a): B and H lower bounds increase in d; `dcap` is certified by the gas/byte bound
   failing at (dcap+1, u=1, l=7, D=0, m=b).
7. **risk**: `PorsOrder.risk_antitone` (Prior.lean) — expectation is antitone in h. For each (k,a) the
   certificate gives h0 with a certified lower bound expectation(20, h0−1, k, a) > 2^-128, so all
   d·u < h0 are rejected; or, when risk is certified above 2^-128 at the largest reachable h
   (computed by the checker from the byte/gas bound), the whole (k,a) pair is rejected.
8. **length tail**: the D-cap Dm(l) from the gas bound decreases in l (B grows with l, H does not);
   the first l with no admissible D closes all larger l (`gas_tail`).
9. **radix interval for fixed (k,a,d,u,l)**: w < W(l) (least full radix) fails capacity. For w ≥ W let
   room(w) = ⌊(10^7 − (3k2^a+1) − d(2^u(lw+2)−1))/d⌋ (max affordable attempts). Since
   N(w,l,D) ≤ C(D+l−1,l−1) ≤ C(Dm+l−1,l−1) (Prior.lean `layer_bound`) and attempts ≥ w,
   tail(w) := room(w) < w ∨ w^l > room(w)·C(Dm+l−1,l−1) rejects w, and tail(w) ⇒ tail(w+1)
   (room nonincreasing, w^l increasing). So one check at the tail start closes the infinite radix tail.
10. **deficits for an explicit radix**: D > min(Dm,(w−1)l) fails gas or has an empty layer; D ∈ [0,Dx]
    fails the composition bound (monotone in D); each remaining D is either rejected by exact attempts
    (`sign_exact`: ⌈w^l/N⌉ > room) or evaluated exactly with the chooser (`exact`).

## Directed risk arithmetic

`risk_exceeds(h,k,a)` sums, over a window r0..r1 of occupancies, floor-rounded lower bounds of
mass(r) = C(2^20,r)(2^h−1)^(2^20−r)/2^(h·2^20) and clip(r) = C(min(r,2^a)k,k)/C(k2^a,k), using
mantissa/exponent numbers with ≥ 900-bit mantissas and floor rounding at every multiplication and
division. All omitted terms are ≥ 0, so a sum strictly above 2^-128 certifies insecurity. The generator
uses a separately written 768-bit version. No upper bound on risk is used: secure-looking points are
excluded by bytes/gas/signing/chooser instead, so a feasible survivor would be reported, not hidden.

## Certificate schema (`pors-exclusion-q20/v1`)

```
{schema, log2_qs:20, q_s, gas_threshold:147693, sign_cap, raw_verifier_cap, kmax, amax:21, umax:15, lmin:7,
 counterexamples: [ {d,u,h,k,a,w,l,s,m,B,H,G,signing,q_s} ... ],          # empty here
 ka: [ [k,a,"gas"|"sign"|"chooser"] | [k,a,"risk",h_reach]
     | [k,a,"split",h0,dcap,[ [d,[ [u,"risk"|"gas"|"sign"] | [u,"lengths",L] ]] ... ]] ] }
L = [ [l_lo,l_hi,"tail"] | [l,l,"radix",w_tail,[ [w,Dx,Dw,[ [D,"sign_exact"] | [D,"exact",m|null] ]] ]]
    ..., [l,null,"gas_tail"] ]
```

Rows are in lexicographic order and must tile: (k,a) ∈ [1,kmax]×[1,21]; d ∈ [1,dcap]; u ∈ [1,15];
l ∈ [7,∞) ending in `gas_tail`; w ∈ [W(l), w_tail) explicit; D ∈ [Dx+1, Dw] explicit.
`MANIFEST.json` stores the sha256 of the exact bytes and the counts; `check.py` recomputes both.

## Recorded run (this commit)

| stage | count |
|---|---:|
| (k,a) pairs | 4,620 (gas 3,958 · chooser 113 · risk 136 · sign 27 · split 386) |
| (k,a,d,u) shapes in split pairs | 90,000 (risk 43,307 · gas 35,385 · sign 2,764 · to lengths 8,544) |
| lengths | 53,922 (radix tail at least radix 53,874 · explicit radices 48) |
| explicit radices / deficits | 48 / 267 (sign_exact 176 · exact chooser evaluation 91) |
| counterexamples | 0 |

`check.py` also runs 10 tamper tests (deleted (k,a) row, deleted u interval, deleted length interval,
moved length boundary, raised risk boundary h0, lowered d cutoff, lowered radix tail start, deleted
deficit, altered manifest count, altered threshold); each must be rejected even after re-hashing.

## Source correspondence

* Model: FloorStudy/Model.lean `PorsAdmissible`, `porsBytes`, `porsVerifier`, `porsSigning`, `trackGas`
  (Prior.lean SHA-256 029f285a…a9b1). Study: nconsigny/EVM-SPHINCs-Parameters@00d4244949b27dd5e419d988037f55918b8aa7a6
  `costs.sage` (compute_size :430-470, compute_signing_time :509-640, compute_verification_time :641-700,
  pors tree geometry/mmax :350-508, total gas :110-165) and `security.sage` (qhitprob/p_forge_pors_fp :82-100);
  see FloorStudy/SOURCES.md for the line map.
* Prior algorithm: hrishikeshio/post-quantum-signatures@7022c7f96f20e2d224ebe1f016d4411ca336cdb1
  `certificates/all-radix-gas/pors/min_gas.py` (same reduction ideas: B ≤ ⌊g/40⌋, a ≤ 22, u ≤ 21,
  composition bound w^l ≤ room·C(D+l−1,l−1), largest threshold for the grinding lower bound). Its formulas
  were checked by reproducing its q=2^20 headline witness exactly (m, B, H, G, signing). Differences: this
  certificate covers every d, u ≤ 15, every l ≥ 7 and every radix by explicit tails, uses the Lean chooser
  (including b = (k−1)a ∸ 22 when (k−1)a < 22, where count(T,k,0)=0 rejects), records every interval, and
  replays independently.

## Lean translation interface (compact)

Target statement (not proved here):

```lean
theorem FloorStudy.pors_exclusion_20 :
  ∀ d u k a w l s m, PorsAdmissible 20 d u k a w l s m →
    147693 ≤ trackGas (porsBytes d u k m l) (porsVerifier d u k m w l s)
```

Suggested decomposition (one lemma per reason, all on ℕ except the risk step):
1. `bytes_lb`, `H_lb`: m ≥ b from `PorsModel.choice` ⇒ porsBytes ≥ bytes at m=b, porsVerifier ≥ H at m=b.
2. `cost_pos`: choice ⇒ 1 ≤ PorsModel.cost; `attempts_ge_w`: N ≤ w^(l−1) ⇒ w ≤ attempts.
3. `short_length`, `capacity_chain` (exists), `height_cut`, `width_cut`, `k_cut`, `d_cut` (decide on boundaries).
4. `risk_cut k a h0`: `1/2^128 < PorsOrder.expectation 20 (h0−1) k a` (per (k,a) — the expensive step; needs a
   verified directed-rounding evaluator or a `PorsLower`-style lower mass bound as in Prior.lean
   `PorsEndpoints.exact_bad`) + `PorsOrder.risk_antitone`.
5. `radix_tail_mono`: tail(w) → tail(w+1); `layer_bound` (exists) for the composition bound.
6. `chooser_empty k a`: count(tree k a) k b = 0 (decide via `PorsCdf.count`), and exact `choice` evaluation
   at the 91 exact points (decide; `PorsCdf.correct` gives a fast count).
7. A checker `Cert → Bool` over the JSON schema with a soundness lemma `check c = true → exclusion`, run by
   `decide`/kernel reduction (no `native_decide`). Allowed axioms only: propext, Classical.choice, Quot.sound.

## Remaining nonformal steps

* Everything above is a Python replay; no Lean file is added (Lean ownership lies with other targets).
* Soundness of the directed pseudo-float risk lower bound and of the r-window truncation is argued, not proved.
* `attempts ≥ w`, the monotonicity lemmas 6–10, `risk_antitone` use (proved in Prior.lean), and the
  equality of the Python chooser/count/tree with `PorsModel.choice`/`PorsCdf.count`/`PorsModel.tree` are
  argued and tested (positive control), not formally linked.
* The exclusion is for this study predicate and caps, not a cryptographic security reduction; combined
  with the FORS+C certificate it gives a numerical (not yet kernel-checked) G floor at q_s = 2^20.
