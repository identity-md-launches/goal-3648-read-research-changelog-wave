# q16 PORS+FP rejection lemmas

This module proves failure of the **study's predicate**, not a full security
reduction. The only probability model used is the pinned
`PorsOrder.expectation` in `FloorStudy/Prior.lean`.

Import `FloorStudy.RiskLower16.Endpoints` for the full data and proofs; import
`FloorStudy.RiskLower16.Bounds` if only the general directed-rounding rule
is needed. All declarations below are in namespace `FloorStudy.RiskLower16`.

- `qlow h` computes a lower bound at scale 2^512, starting with the
  floor of 2^512 (2^h-1)/2^h. `qlow_eq h hh` proves that for h≤512 this
  is exactly the certificate's initial value followed by 16 floor-rounded
  squarings (the recurrence `squares`). `power_bound h` proves that
  dividing the result by the scale gives a lower bound on (1-2^-h)^65536.
- `numerator h k a R` is the certificate's Horner sum, including
  the clipped binomial coefficient. `numerator_eq` proves its
  scaled rational sum identity; `fast_eq` verifies the efficient coefficient
  calculation by descending factorial.
- `rejection {h k a R} : valid h k a R = true →
  1/(2:ℚ)^128 < PorsOrder.expectation 16 h k a`.
  `valid` is the exact strict natural-number comparison, with R≤65536.
  The proof bounds each nonnegative head term from below, then extends
  the head to the full nonnegative sum. It does not evaluate that full sum.
- `reject_height {h H k a R} (hk : 0<k) (hh : h≤H) :
  valid H k a R = true → 1/(2:ℚ)^128 < PorsOrder.expectation 16 h k a`.
- **For certificate consumers:** `covered_sound {h k a} (hk : 0<k)
  (hv : covered h k a = true) :
  1/(2:ℚ)^128 < PorsOrder.expectation 16 h k a`.
  `covered` tests whether an endpoint in the kernel-verified set dominates
  (h,k,a). Hence it can also reject all lower heights without depending on R.
  Use `by decide +kernel` to establish the Boolean test on a concrete row,
  or reuse the `group_sound` theorem for groups.
- `endpoint_sound (row : Row) (hm : row ∈ endpoints)
  (hk : 0<row.2.1) : 1/(2:ℚ)^128 <
  PorsOrder.expectation 16 row.1 row.2.1 row.2.2.1`.
  Here a Row is (h,k,a,R); `endpoints` contains all distinct R-node
  endpoints from q16.json (height d·hi, not just hi).

The 8,031 distinct rows are assigned to 240 maximal rows under componentwise
(h,k,a) order. This is safe by the unchanged `risk_antitone` theorem.
Each Group contains a maximal row and its assigned distinct endpoints.
The 24 Chunk modules independently check the strict integer comparison on
each maximal row and every member's dominance relation via kernel reduction.
`groups_valid` combines their proofs. No external computation of the
probability is trusted. `generate.py` deterministically extracts and groups
the rows from the pinned certificate, and independently checks the root
comparisons with Python integers; it is a data generation/correspondence
tool, not part of the trusted proof.

Checks from the root:

```sh
python3 -B FloorStudy/RiskLower16/generate.py --check
python3 -B floorcheck/run.py FloorStudy.RiskLower16.Probe
```

The typed probe checks the exported interface and its axiom dependencies.
