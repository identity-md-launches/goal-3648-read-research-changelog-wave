# Exact PORS+FP attainment data

| `p` | `(h,d,k,a,w,l,S,m)` | `(sig_bytes, verifier_hashes, eip7623_total_gas, signing_hashes, q_s)` | Chooser rejections |
|---|---|---|---|
| 16 | (14, 1, 9, 17, 5, 56, 160, 118) | (3188, 208, 127520, 9980271, 65536) | 114–117 |
| 20 | (26, 2, 9, 14, 6, 50, 180, 92) | (3672, 272, 147693, 8717353, 1048576) | 90–91 |

The two rows give achievable upper bounds for the gas minimum in
`FloorStudy.Model`. The domain uses 16-byte digests, `q_s = 2^p` for
`p ∈ {16,20}`, positive integers `d,u` with `h = d*u` (including
`d = 1`), all integer radices `w ≥ 2`, positive full-word lengths
`w^l ≥ 2^128`, and nonempty target-sum layers. The benchmark imposes
signing ≤ 10,000,000 and raw verifier hashes ≤ 450. The broader model includes
FORS+C. These PORS+FP witnesses characterize the study's security predicate.
A full security reduction, universal gas exclusion, Lean witness replay and
six-kernel certification are outside this certificate.

The original Sage `compute_wots_l` uses `floor(128/log₂(w))` for WOTS+C.
For these radices it gives 55 and 49, below the respective full-word lengths
56 and 50. Correspondence to the Sage cost functions therefore supplies
the certified lengths explicitly. The result covers the full-word domain
of the Lean model.

## Offline replay and schema

```sh
python3 -B certificates/attainment/check.py
python3 -B certificates/attainment/certify.py
```

The first command imports only the local integer replay and Python's
standard library. The second regenerates `witnesses.json` from the fixed
candidate inputs. The generator uses inclusion-exclusion for digit counts
and a tree histogram for subsets. The checker uses packed integer
polynomials and recomputes every certificate field, including the sizes,
costs and rational bounds. Expected published tuples are checked after
recomputation. An optional positional path lets the checker validate a
separate copy of the saved JSON.

`witnesses.json` has schema identifier `pors-attainment-v1` and a
`witnesses` array ordered by `p`. Each witness contains:

- `p`, `params`, `u` and the reported five-element `tuple`.
- `gas` with both headline branches, their maximum, and separate Sage
  calibration fields. Headline gas uses
  `max(16*B + round_even((36117580 + 194204*H)/1000), 40*B)` with raw
  `H`. Calibration uses `ops = H + m + 5*ceil(log₂(t)) + 26` and the
  long coefficients, producing 175877 and 188088 respectively. Both
  conventions assume nonzero calldata and exclude transaction base gas.
- `wots` with the space `w^l`, exact count, ceiling of space divided
  by count, and the base for coefficient extraction.
- `octopus` with `leaves = t = k*2^a`, height, total subset count
  `C(t,k)`, packing stride and packing base.
- `chooser` with the start, support, component costs, shared right-hand
  side, and every row through the selected cutoff. Each row has `m`,
  the cumulative favorable subset count, its ceiling-divided attempts, the
  left-hand side and the strict comparison result. Both starts are supported
  and both selections strictly pass before step 20.
- `risk` with exact reduced rational pairs `[numerator, denominator]`,
  the head endpoint `R = head_last`, the reciprocal truncation degree,
  the head factors in order from `r=0` through `R`, the head and tail
  bounds, and their sum. The risk endpoint is independent of the chooser.

## Count and chooser correspondence

Hrishikesh Huilgolkar (@hrishikeshio) published the prior all-radix gas
candidates and the Lean machinery preserved in `FloorStudy/Prior.lean`.
Pinned source snapshots are provided for offline inspection. The prior
scanner and its audit and Sage scripts are reference snapshots with their
original layouts and dependencies. Replay uses the maintained local scripts
above. [Prior gas certificates](https://github.com/hrishikeshio/post-quantum-signatures/tree/7022c7f96f20e2d224ebe1f016d4411ca336cdb1/certificates/all-radix-gas)
· [Prior audit module](https://github.com/hrishikeshio/post-quantum-signatures/blob/4e894ef38adfdb5223bcca7638ea82db4576c726/certificates/all-radix-floor/pors/audit.py)

The digit layer count is the coefficient of `Y^S` in
`(1 + Y + ⋯ + Y^(w-1))^l`. The generator's inclusion-exclusion formula
matches `compute_nu`. The checker evaluates this polynomial at the
saved packing base, which exceeds `w^l+1`, and extracts the digit.
For Lean, `PorsWords.actual_card` identifies the layer cardinality with
`PorsWords.target`. The proof of the private `PorsWords.coeff` in
`Prior.lean` shows how to instantiate the same coefficient argument
using `PorsDecode.decode`. [Pinned costs.sage](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L304-L349)

At a fork, a subset confined to one child adds one authentication node for
the missing sibling. A subset meeting both children adds the children's
authentication sizes. These are the three cases in `PorsOctopus.choices`.
Writing `X` for the selection variable and `Y` for authentication size,
the leaf polynomial is `X` and the fork polynomial is
`L*R + Y*(L+R)`. Substituting the saved base for `Y` and its stride power
for `X` gives the `PorsOctopus.pack` inputs. Reduce modulo `X^(k+1)`.
The stride exceeds `k*height` and each queried cutoff. The base minus one
exceeds `(2*t)^k`. Thus `PorsCdf.correct` gives the saved cumulative
counts via `readCount`, and `PorsOctopus.pack_full` compresses perfect
subtrees. The generator instead partitions the selection between the
children and counts each authentication size explicitly. [Pinned Octopus PMF](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/octopus_pmf.py)

For each cutoff the Octopus work is `ceil(C(t,k)/count)`. The proof of
selection uses `PorsModel.choice` and `PorsModel.accepts`. Start at
`(k-1)*a-22`, check up to 20 successive cutoffs, and compare
`100*PORS_gas < 111*FORS_gas`, including the common hypertree in both.
The twentieth cutoff is the fallback in the model. Each Octopus attempt
costs two hashes, with gas charges 48 + 48 from the Hmsg and PRFmsg input
lengths. Signing is the sum of hypertree, fixed PORS and Octopus hashes.
The verifier and signature counts follow `PorsRadix.verifier` and
`PorsRadix.bytes`. [Pinned costs.sage](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L430-L734)

## Risk inequality for Lean replay

Write `q = 2^p`, `L = 2^h`, and let `X` be binomial with `q`
trials and hit probability `1/L`. The normalized
`PorsOrder.expectation` is the expectation of
`C(min(k*X,t),k)/C(t,k)`. For `r ≤ R` the factor
`(1-1/L)^(q-r)` is at most `(1-1/L)^(q-R)`. This last value is the
reciprocal of `(1+1/(L-1))^(q-R)`. Truncate its binomial expansion after
degree `J = survival_degree` to get a positive lower bound, then invert
to obtain `survival_upper`. The head terms multiply this bound by
`C(q,r)*C(min(k*r,t),k)/(L^r*C(t,k))`. Degree zero just uses 1.

The normalized forgery factor is at most 1 for every tail index.
With `s = R+1`, on `X ≥ s` we have `C(X,s) ≥ 1`. The factorial
moment `E[C(X,s)] = C(q,s)/L^s` counts subsets of `s` successful
trials by linearity. In a sum-only proof, rewrite
`C(q,r)*C(r,s) = C(q,s)*C(q-s,r-s)` and sum the shifted normalized
binomial masses by the binomial theorem. This proves the saved tail bound.
Adding the head and tail certifies risk ≤ `2^-128` by cross
multiplication. At p=16 the risk upper bound times `2^128` is below
`61/100`. At p=20 it is below `7/200`. The bound applies to the full
clipped expectation, including all omitted collision counts.
[Pinned security.sage](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/security.sage#L82-L152)
