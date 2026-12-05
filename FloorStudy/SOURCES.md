# FloorStudy sources and model-to-source map

## Credited prior proof

`FloorStudy/Prior.lean` is a byte-identical copy of `Global.lean` by
**Hrishikesh Huilgolkar (@hrishikeshio)**.

- [Credited Global.lean source](https://github.com/hrishikeshio/post-quantum-signatures/blob/e82a5546f5642c3bc4c13f1f6fbf7de74be4140b/certificates/all-radix-floor/global/Global.lean)
- SHA-256 is `029f285a94d25602a04e10039d40add292cfb5b36197faa4cf70bcd06a27a9b1` (verified on copy)
- `SignatureSize.full_word_minima` gives byte minima of 2,792 at q_s = 2^16 and 3,000 at q_s = 2^20 in the full-word domain.

Huilgolkar also published the prior gas search, witness data, and Sage replay.
[All-radix gas certificates](https://github.com/hrishikeshio/post-quantum-signatures/tree/7022c7f96f20e2d224ebe1f016d4411ca336cdb1/certificates/all-radix-gas)

The project pins Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lakefile.toml`).

## Study sources

The correspondence below uses `costs.sage` and `security.sage` from the pinned study.
[Pinned study](https://github.com/nconsigny/EVM-SPHINCs-Parameters/tree/00d4244949b27dd5e419d988037f55918b8aa7a6) · [Study discussion, §3.5](https://ethresear.ch/t/25165)

| Lean (FloorStudy) | Prior definition | Study source @00d42449 |
|---|---|---|
| `porsBytes` | `PorsRadix.bytes` = 32 + 16(k+m) + d(16(l+u)+4) | `costs.sage:430-470` `compute_size` (W+C_P+FP: R + (k+mmax)·16 + d·(h'·16 + l·16 + counter)) |
| `porsVerifier` (raw H) | `PorsRadix.verifier` = 1+k+m+d((w−1)l−S+2)+du | `costs.sage:641-700` `compute_verification_time` (`hashes = 1 + h_fts + d*h_wots + h`, h_fts = k+mmax) |
| `porsSigning` | `PorsRadix.signer` with `PorsModel.cost` | `costs.sage:509-640` `compute_signing_time` (W+C_P+FP branch, expected search) |
| `porsTree`, `PorsModel.choice` | exact Octopus subset count and gas-ratio chooser | `costs.sage:350-363` `compute_pors_tree_geometry`, `:381-388` `exp_work_from_mmax`, `:472-508` `compute_mmax` |
| PORS risk `PorsOrder.expectation` | clipped occupancy | `security.sage:82-88` `qhitprob`, `:96-100` `p_forge_pors_fp`, `:102-` `compute_security` |
| `forsBytes` | `ForsRisk.forsBytes` = 32+16((k−1)(a+1)+du+dl)+4d | `costs.sage:430-470` (W+C_F+C) |
| `forsVerifier` (raw H) | `ForsRisk.forsVerify` = 2+du+(k−1)(a+1)+d((w−1)l−S+2) | `costs.sage:641-700` (W+C_F+C: h_fts = (k−1)+(k−1)a+1) |
| `forsSigning` | `ForsRisk.forsSign` (z forced-zero bits, 2 hashes per attempt) | `costs.sage:509-640` (W+C_F+C, z = a) |
| FORS risk `ForsRisk.risk` | effective (k−1)-tree risk | `security.sage:82-94` `qhitprob`, `p_forge_fors` |
| WOTS+C `layer w l s`, `attempts` | full-word radix words with digit sum S | `costs.sage:304-322` `compute_wots_l`, `:323-349` `compute_nu` |
| `trackGas B X` | (new) | `costs.sage:94-165` gives the EIP-7623 max structure for all-nonzero calldata, and the track specifies exact decimal coefficients and raw hashes |
| `forsOps`, `porsOps` (calibrated) | (new) | `costs.sage:702-734` `estimate_contract_verify_gas` |
| caps 10,000,000 / 450 | `SignatureSize.pors/fors` | track box: 10M signing hashes = 2.0 s at `costs.sage:67` (5M Keccak/s); 450 raw verifier hashes (C7) |

## Raw H vs the calibrated Sage operation count

`Feasible p B H signing` uses **raw** verifier hash counts H, the `hashes` field of
`compute_verification_time`. The Sage gas estimate `estimate_contract_verify_gas` applies
`ASM_MODEL_INTERCEPT + ASM_MODEL_PER_OP · ops` to a different count, the **calibrated
operation count** `ops`:

- FORS+C: `ops = H + 1` (`FloorStudy.forsOps_eq`).
- PORS+FP: `ops = H + m + 5·⌈log₂(k·2^a)⌉ + 26` (`FloorStudy.porsOps_eq`).

`trackGas_eq_headlineGas` identifies the Model entry point with
`FloorStudy.headlineGas`. Both use `FloorStudy.execGas`, which rounds `(36117580 + 194204·H)/1000` to nearest with
ties to even. `headlineGas_eq_rat` gives the exact rational interpretation.
At H = 230 the interval midpoint is 80784.5 and `execGas_230` gives 80784.
The total is `max(16·B + execGas H, 40·B)` for all-nonzero calldata, excluding
transaction base gas, in the EIP-7623 branch.

The Sage estimator uses floating coefficients 36117.58115183245 and
194.2041884816754 with `round` on its calibrated input. The calibration
example `trackGas 3204 316 = 148750` evaluates the headline formula at
316 calibrated ops to reproduce the reported PR 132 value.

## Domain and source correspondence

For the reported regimes, q_s = 2^p with p ∈ {16, 20}. Digests are 16 bytes.
The model ranges over positive integers d and u with h = d·u, including
single-tree d = 1. For each integer w ≥ 2 it allows every positive length l
with w^l ≥ 2^128 and every target sum S with a nonempty digit layer.
WOTS+C grinding assumes uniform independent digits over the full word.
The signing cap is 10,000,000 expected hashes and the raw H cap is 450.

- **Capacity and length.** Sage's WOTS+C helper uses floor division
  `128 // log(w, 2)`. At radices where that length has insufficient capacity
  it falls outside the Lean byte theorem. The theorem covers the
  capacity-satisfying ceiling length and longer words. An exact equivalence
  with the unmodified floor-length Sage domain remains an open obligation.
- **Security predicate.** The PORS+FP predicate uses the exact clipped
  occupancy expectation with threshold 2^−128. FORS+C uses the effective
  k−1-tree occupancy risk times 2^−z, with z ≥ a and a charge of two
  signing hashes per forced-zero attempt. The study signer fixes z = a.
  The generic FORS function in `security.sage` takes the power k for its
  tree-count input. Its numerical loop stops on a small tail term and
  returns a floating estimate. The Lean inequalities specify exact risk
  predicates with the effective FORS+C interpretation.
- **PORS chooser.** `PorsModel.choice` uses exact Octopus subset counts,
  integer ceiling for expected attempts, and a strict 111/100 signing-gas
  ratio. It requires a positive count at the starting cutoff and selects
  the first accepting cutoff among twenty candidates, with the twentieth
  as fallback. Sage computes the ratio and CDF numerically and starts at
  the signed cutoff `(k−1)·a−22`. The Lean model uses natural subtraction
  with its supported starting-cutoff predicate. Equivalence of those
  choices throughout the source domain remains to be proved.

`byte_projection` transfers the full-word byte set from the credited proof.
`byte_minima_16` and `byte_minima_20` give attainment and exclusion for the
model at their respective budgets. The compatibility theorems give the
gas metric used to state future attainment and universal exclusion
results. A universal gas floor still requires both results in each regime.
The security statements characterize the stated study predicates. A full
security reduction is outside their scope.
