# q16 PORS+FP gas exclusion

`Main.lean` exports

```lean
FloorStudy.PorsExclusion16.gas_floor :
  ∀ d u k a w l s m : ℕ,
    FloorStudy.PorsAdmissible 16 d u k a w l s m →
    127520 ≤ FloorStudy.trackGas (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s)
```

The unchanged `FloorStudy.Model` and credited `Prior.lean` (Hrishikesh Huilgolkar)
are imported. The theorem characterizes the EF study's security predicate within
the signer cap (10,000,000) and raw verifier cap (450); it is not a full security
reduction. `trackGas` uses raw verifier hashes and exact nearest-even rounding.

The module layout follows the landed q20 sibling (`FloorStudy/PorsExclusion20`).
`generate.py` (run `python3 -B FloorStudy/PorsExclusion16/generate.py` from the
root) loads the arithmetic of `certificates/pors-exclusion/q16/check.py`, pins
`data/q16.json` by SHA-256 `346f69ea…99da`, and fills the data lists. It cross-checks
the certificate's single `O` leaf `(k,a,d,u,m,l,w,s) = (9,17,1,14,117,56,5,158)`:
here it is the exact-chooser leaf `(9,17,1,14,l=56,w=5,D=66)`, whose first accepted
cutoff is 119, so `m = 117` is rejected by the kernel-checked chooser (every
cutoff from the start 114 below the chosen one fails `fastAccept`).

Kernel-checked chunks (all `decide +kernel`):

* `PairData`: all 3,696 pairs `k ≤ 176, a ≤ 21` (the strict envelope bound):
  3,156 gas, 19 signer, 113 empty-chooser, 222 risk (via `RiskLower16.covered`),
  186 split rows (split boundary `h₀` with `covered (h₀-1)`, plus `d` caps).
* `ShapeData`/`ShapeDomain`: 530 split shapes `(k,a,d,u)` that survive risk,
  signer and gas at length 19, equal to the direct filter.
* `LengthLow/Mid/High`: 3,755 lengths `19 ≤ l ≤ 194` equal to the strict-gas
  filter; each records the gas deficit cap and a closed radix tail or an explicit radix.
* `RadixData`: 17 explicit radix rows; `LeafData`: 153 deficit leaves (80 exact
  WOTS signer rejections, 73 exact chooser leaves, `ChooserLeaves`).

`PairCoverage`, `Geometry`, `LengthCoverage`, `RadixCoverage` and `LeafCoverage`
link the finite records to every admissible tuple of the unbounded domain.

```sh
python3 -B floorcheck/run.py FloorStudy.PorsExclusion16.Probe
```
