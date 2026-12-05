# q20 PORS+FP risk rejection lemmas (`FloorStudy.RiskLower20`)

Proves failure of the **study's predicate** `PorsOrder.expectation 20 h k a ≤ 2^-128`
(unchanged `FloorStudy/Prior.lean`, Hrishikesh Huilgolkar; `FloorStudy.Model`) at every
rejection endpoint of `certificates/pors-exclusion/q20`. The theorem characterises the study's
predicate, not a full security reduction.

## Rule (Bounds.lean)

* `qlow h` = floor-rounded dyadic lower bound at scale 2^1024: start
  `⌊2^1024 (2^h-1)/2^h⌋ = 2^1024 - 2^(1024-h)` (`qlow_eq`, h ≤ 1024), then 20 floor-rounded
  squarings (`squares`). `power_bound`: `qlow h / 2^1024 ≤ (1-2^-h)^(2^20)` — every rounding is
  downward (Prior `PorsLower.pow_lower`). This is the mantissa; the exponent is the explicit
  power 2^(1024 + h·R).
* `numerator h k a R`: exact Horner sum of the retained binomial window r = 1..R of
  `C(2^20,r)·2^(-h r)·C(min(r,2^a)k, k)` (`numerator_eq`). Discarded terms r = 0 and r > R are
  nonnegative; `(1-p)^(q-r) ≥ (1-p)^q` is used for every retained term (rounding down).
* `valid h k a R := R ≤ 2^20 ∧ C(2^a k,k)·2^(1024+hR) < qlow h · numerator h k a R · 2^128`
  (exact natural numbers). `rejection : valid h k a R = true → 1/2^128 < expectation 20 h k a`.
* `reject_height`: transfer to all h ≤ H with `PorsOrder.risk_antitone`.

## Endpoints (Groups.lean, Chunk00–27.lean, Data.lean, Main.lean)

Distinct endpoints: `[k,a,"risk",H]` → (H,k,a) (136) and `[k,a,"split",h0,…]`, h0 ≥ 2 →
(h0−1,k,a) (386); 522 distinct. Instead of the certificate's 900-bit pseudo-float window,
each endpoint is replaced (sound simpler bound, rechecked in the kernel) by a row (H',k,a,R)
with H' ≥ h and small R (≤ 256), found by `generate.py`; antitonicity in (h,k,a) transfers it.
The rows are reduced to 326 componentwise-maximal roots, grouped into `Group`s
(`group_sound`, `dominated_rejection`), 12 per chunk, each checked by `decide +kernel`.

Consumer interface (import `FloorStudy.RiskLower20.Main`):

* `covered_sound {h k a} (hk : 0<k) (hv : covered h k a = true) : 1/(2:ℚ)^128 < PorsOrder.expectation 20 h k a`
* `covered_height {h H k a} (hk : 0<k) (hh : h ≤ H) (hv : covered H k a = true) : …`
* `endpoint_sound (e : Endpoint) (hm : e ∈ endpoints) (hk : 0 < e.2.1) : …`
* `risk_row_sound {k a H h} (hm : (k,a,H) ∈ riskRows) (hk : 0<k) (hh : h ≤ H) : …`
* `split_row_sound {k a h0 h} (hm : (k,a,h0) ∈ splitRows) (hk : 0<k) (hh : h < h0) : …`

`riskRows`/`splitRows` are the certificate rows (k,a,h) in certificate order.

## Checks (from the repository root)

```sh
python3 -B FloorStudy/RiskLower20/generate.py --check   # data matches the pinned certificate
python3 -B floorcheck/run.py FloorStudy.RiskLower20.Probe
```

`generate.py` (stdlib, no floats) pins the certificate by SHA-256 and is not trusted by Lean.
