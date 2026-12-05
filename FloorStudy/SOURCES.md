# FloorStudy sources and model-to-source map

## Credited prior proof

`FloorStudy/Prior.lean` is a byte-identical copy of `Global.lean` by
**Hrishikesh Huilgolkar (@hrishikeshio)**.

- [Credited Global.lean source](https://github.com/hrishikeshio/post-quantum-signatures/blob/e82a5546f5642c3bc4c13f1f6fbf7de74be4140b/certificates/all-radix-floor/global/Global.lean)
- SHA-256 is `029f285a94d25602a04e10039d40add292cfb5b36197faa4cf70bcd06a27a9b1` (verified on copy, and again by `certificates/integration/check.py`)
- `SignatureSize.full_word_minima` gives byte minima of 2,792 at q_s = 2^16 and 3,000 at q_s = 2^20 in the full-word domain.

Huilgolkar also published the prior gas search, witness data, and Sage replay.
[All-radix gas certificates](https://github.com/hrishikeshio/post-quantum-signatures/tree/7022c7f96f20e2d224ebe1f016d4411ca336cdb1/certificates/all-radix-gas)

The project pins Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lakefile.toml`).

## Module layout

- `FloorStudy/Gas.lean` holds the canonical gas implementation. It is standalone and
  imports Mathlib only. It defines `execNum`, `roundHalfEvenDiv`, `execGas`,
  `headlineGas`, `ratRoundHalfEven` and all arithmetic lemmas about them.
- `FloorStudy/Model.lean` imports `FloorStudy.Prior` and `FloorStudy.Gas`. It defines
  the feasible set (`PorsAdmissible`, `ForsAdmissible`, `Feasible`) and the byte
  theorems. Its public metric names reuse the Gas definitions:
  `roundHalfEvenMilli n := roundHalfEvenDiv n 1000` and
  `trackGas B X := headlineGas B X`.
- `FloorStudy.lean` imports `Prior`, `Model` and `Gas` together. If either module
  defined `FloorStudy.execGas` a second time, this combined import would fail. The
  integration check builds it.

## Study sources

The correspondence below uses `costs.sage` and `security.sage` from the pinned study.
[Pinned study](https://github.com/nconsigny/EVM-SPHINCs-Parameters/tree/00d4244949b27dd5e419d988037f55918b8aa7a6) · [Study discussion, §3.5](https://ethresear.ch/t/25165)

| Lean (FloorStudy) | Prior definition | Study source @00d42449 |
|---|---|---|
| `porsBytes` | `PorsRadix.bytes` = 32 + 16(k+m) + d(16(l+u)+4) | `costs.sage:430-470` `compute_size` (W+C_P+FP: R + (k+mmax)·16 + d·(h'·16 + l·16 + counter)) |
| `porsVerifier` (raw H) | `PorsRadix.verifier` = 1+k+m+d((w−1)l−S+2)+du | `costs.sage:641-700` `compute_verification_time` (`hashes = 1 + h_fts + d*h_wots + h`, h_fts = k+mmax) |
| `porsSigning` | `PorsRadix.signer` with `PorsModel.cost` | `costs.sage:509-640` `compute_signing_time` (W+C_P+FP branch, expected search) |
| `porsTree`, `PorsModel.choice` | exact Octopus subset count and gas-ratio chooser | `costs.sage:350-363` `compute_pors_tree_geometry`, `:381-388` `exp_work_from_mmax`, `:472-506` `compute_mmax` |
| PORS risk `PorsOrder.expectation` | clipped occupancy | `security.sage:82-88` `qhitprob`, `:96-100` `p_forge_pors_fp`, `:102-` `compute_security` |
| `forsBytes` | `ForsRisk.forsBytes` = 32+16((k−1)(a+1)+du+dl)+4d | `costs.sage:430-470` (W+C_F+C) |
| `forsVerifier` (raw H) | `ForsRisk.forsVerify` = 2+du+(k−1)(a+1)+d((w−1)l−S+2) | `costs.sage:641-700` (W+C_F+C: h_fts = (k−1)+(k−1)a+1) |
| `forsSigning` | `ForsRisk.forsSign` (z forced-zero bits, 2 hashes per attempt) | `costs.sage:509-640` (W+C_F+C, z = a) |
| FORS risk `ForsRisk.risk` | effective (k−1)-tree risk | `security.sage:82-94` `qhitprob`, `p_forge_fors` |
| WOTS+C `layer w l s`, `attempts` | full-word radix words with digit sum S | `costs.sage:304-321` `compute_wots_l`, `:323-349` `compute_nu` |
| `execGas`, `headlineGas` (Gas), `trackGas` (Model) | (new) | `costs.sage:55-56, 98-118, 129-156` give the EIP-7623 `max` structure for all-nonzero calldata; the track fixes the decimal coefficients and the raw-H input |
| `forsOps`, `porsOps` (calibrated) | (new) | `costs.sage:702-734` `estimate_contract_verify_gas` |
| caps 10,000,000 / 450 | `SignatureSize.pors/fors` | track box: 10M signing hashes = 2.0 s at `costs.sage:67` (5M Keccak/s); 450 raw verifier hashes (C7) |

## Domain

For the reported regimes, q_s = 2^p with p ∈ {16, 20}. Digests are 16 bytes.
The model ranges over all positive integers d and u with h = d·u, including
single-tree d = 1. For each integer w ≥ 2 it allows every positive length l
with w^l ≥ 2^128 and every target sum S with a nonempty digit layer.
WOTS+C grinding assumes uniform independent digits over the full word.
The signing cap is 10,000,000 expected hashes, and the raw verifier hash cap is
H ≤ 450. The box is the track's own setting, not a `costs.sage` constant. The
security statements characterize the study's predicate. They are not a full
security reduction.

## Five distinctions

The model differs from the Sage code in five places. Each is listed below.

### 1. Full-word capacity versus the Sage floor length

`Feasible` admits a WOTS+C word of radix w and length l only when its **full-word
capacity** w^l is at least 2^128 (modeling hypothesis M2). Sage's
`compute_wots_l` (`costs.sage:304-321`) uses the floor length
`hashbytes*8 // log(w, 2)` = `128 // log2(w)`. At radices where that floor length
has w^l < 2^128, the Sage configuration is outside the Lean domain. The Lean domain
contains the capacity-satisfying ceiling length and every longer length.
`byte_projection`, `byte_minima_16` and `byte_minima_20` are therefore statements
about the full-word domain.
**Floor-length limitation (kept):** an exact equivalence with the unmodified
floor-length Sage domain is not proved and remains an open obligation.

### 2. Effective FORS+C risk

`ForsAdmissible` uses `ForsRisk.risk (2^p) (d*u) k a * 2^128 ≤ 2^z`. This is the
**effective (k−1)-tree** occupancy risk of FORS+C, with z ≥ a forced-zero grinding
bits, charged at two signing hashes per attempt (M4). The study signer fixes z = a.
The generic `p_forge_fors` (`security.sage:90-94`) raises to the power of its
tree-count argument k. The loop in `compute_security` (`security.sage:131-144`)
stops on a 2^−1250 tail term and returns floating security bits. The Lean
predicate is exact over ℚ and uses the effective-risk reading.
PORS+FP uses the exact clipped occupancy expectation `PorsOrder.expectation ≤ 2^−128` (M3).

### 3. Exact PORS+FP chooser

`PorsModel.choice` (M5) uses exact Octopus subset counts, an integer ceiling for
expected attempts, and a strict 111/100 signing-gas ratio. It requires a positive
count at the starting cutoff. It selects the first accepting cutoff among twenty
candidates and falls back to the twentieth. Sage's `compute_mmax`
(`costs.sage:472-506`) starts at the signed cutoff `(k−1)·a − ceil(350/16)` =
`(k−1)·a − 22`. It evaluates the ratio and the CDF in floating point. The Lean
model uses natural subtraction together with its starting-cutoff predicate.
Equivalence of the two choices over the whole source domain is not proved.

### 4. Floating Sage gas estimator

`estimate_contract_verify_gas` (`costs.sage:702-734`) evaluates
`ASM_MODEL_INTERCEPT + ASM_MODEL_PER_OP · ops`. Its coefficients are the floats
36117.58115183245 and 194.2041884816754 (`costs.sage:60-61`). Its input is a
**calibrated operation count** `ops`, and it applies Python `int(round(·))` to a
float. The calibrated counts are recorded in Lean but are not part of the metric:

- FORS+C: `ops = H + 1` (`FloorStudy.forsOps_eq`).
- PORS+FP: `ops = H + m + 5·⌈log₂(k·2^a)⌉ + 26` (`FloorStudy.porsOps_eq`).

The calibration example `trackGas_pr132 : trackGas 3204 316 = 148750` evaluates the
headline formula at 316 calibrated operations. This reproduces the PR 132 value. It
is the only place where an `ops` value is fed to the metric.

### 5. Raw-H headline gas

The track metric is

  G(B, H) = max(16·B + round_even((36117580 + 194204·H) / 1000), 40·B)

It uses the **truncated decimal** coefficients 36117.58 and 194.204 exactly over ℚ.
It is evaluated at the **raw** verifier hash count H, which is the `hashes` field
of `compute_verification_time`. Rounding is to nearest with ties to even, which
matches Python `round` on an exact value. Mathlib's `round` rounds ties up and is
not used. The value excludes the transaction base gas. It is the EIP-7623 branch for
all-nonzero calldata: 16 gas per standard byte and a floor of 10 · 4 = 40 gas per
byte (`costs.sage:55-56, 98-118, 156`).

There is one canonical implementation, `FloorStudy.execGas H := roundHalfEvenDiv
(execNum H) 1000` in `FloorStudy/Gas.lean`. The Model names are definitional
aliases of it:

- `trackGas_eq_headlineGas (B H) : trackGas B H = headlineGas B H`
- `trackGas_exec (B H) : trackGas B H = max (16 * B + roundHalfEvenMilli (execNum H)) (40 * B)`
- `trackGas_eq_rat (B H) : (trackGas B H : ℤ) = max (16 * (B : ℤ) + ratRoundHalfEven (36117.58 + 194.204 * (H : ℚ))) (40 * (B : ℤ))`
- `roundHalfEvenMilli_eq_ratRound (n) : (roundHalfEvenMilli n : ℤ) = ratRoundHalfEven ((n : ℚ) / 1000)`
- `trackGas_230 (B) : trackGas B 230 = max (16 * B + 80784) (40 * B)`

In the box 0 ≤ H ≤ 450, H = 230 is the only exact tie (80784.5). Nearest-even
gives `execGas_230 : execGas 230 = 80784`, while `mathlib_round_230` shows that
ties-up rounding would give 80785. The Sage estimator evaluated at a calibrated `ops`
can differ from G(B, H). Nothing in Lean identifies the two.

## What is proved and what remains

- Proved: `byte_projection`, `byte_set_eq`, `byte_minima`, `byte_minima_16`,
  `byte_minima_20`, `byte_floor_16` and `byte_floor_20`. They transfer
  Huilgolkar's full-word byte minima to `Feasible`. Also proved: the metric
  equality and rational form above, and every arithmetic lemma of `FloorStudy.Gas`.
  All of these use only `propext`, `Classical.choice` and `Quot.sound`.
- Not proved here: a universal **gas** floor. That needs both an attainment
  witness and a universal exclusion in each regime. Numerical searches and
  conditional lemmas are not universal floors.
- Open: equivalence with the unmodified Sage source domain. This covers the
  floor-length WOTS+C words (distinction 1), the generic FORS risk loop
  (distinction 2) and the floating `compute_mmax` chooser (distinction 3). This
  module repairs interface compatibility only.
