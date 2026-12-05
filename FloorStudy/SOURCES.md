# FloorStudy sources and model-to-source map

## Credited prior proof

`FloorStudy/Prior.lean` is a byte-identical copy of `Global.lean` by
**Hrishikesh Huilgolkar (@hrishikeshio)**:

- Source: https://github.com/hrishikeshio/post-quantum-signatures/blob/e82a5546f5642c3bc4c13f1f6fbf7de74be4140b/certificates/all-radix-floor/global/Global.lean
- SHA-256: `029f285a94d25602a04e10039d40add292cfb5b36197faa4cf70bcd06a27a9b1` (verified on copy)
- Main theorem: `SignatureSize.full_word_minima`. It shows that the least feasible byte size is 2,792 at q_s = 2^16 and 3,000 at q_s = 2^20.
- The file is not edited, so the SHA-256 can be checked. The credit lives here and in the `FloorStudy/Model.lean` docstring.

Toolchain: Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lakefile.toml`).

## Study sources

The pinned study is https://github.com/nconsigny/EVM-SPHINCs-Parameters/tree/00d4244949b27dd5e419d988037f55918b8aa7a6
(`costs.sage`, `security.sage`), along with ethresear.ch/t/25165 §3.5.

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
| `trackGas B X` | (new) | `costs.sage:110-165` `compute_total_verify_gas` (EIP-7623: max(standard + exec, floor)), with constants `costs.sage:60-61` |
| `forsOps`, `porsOps` (calibrated) | (new) | `costs.sage:702-734` `estimate_contract_verify_gas` |
| caps 10,000,000 / 450 | `SignatureSize.pors/fors` | track box: 10M signing hashes = 2.0 s at `costs.sage:67` (5M Keccak/s); 450 raw verifier hashes (C7) |

## Raw H vs the calibrated Sage operation count

`Feasible p B H signing` uses **raw** verifier hash counts H, the `hashes` field of
`compute_verification_time`. The Sage gas estimate `estimate_contract_verify_gas` applies
`ASM_MODEL_INTERCEPT + ASM_MODEL_PER_OP · ops` to a different count, the **calibrated
operation count** `ops`:

- FORS+C: `ops = H + 1` (`FloorStudy.forsOps_eq`).
- PORS+FP: `ops = H + m + 5·⌈log₂(k·2^a)⌉ + 26` (`FloorStudy.porsOps_eq`).

The track metric uses the exact decimals 36117.58 and 194.204 with round-half-to-even
(`FloorStudy.trackGas`, `roundHalfEvenMilli_close`). Sage's floats are
36117.58115183245 and 194.2041884816754, and Sage rounds with Python `round`. As a calibration check,
`trackGas 3204 316 = 148750` reproduces pr-132's FORS+C gas from 316 calibrated ops.

## Modeling hypotheses (inherited, named in Model.lean)

- M1: h = d·u for d, u ≥ 1.
- M2: full-word WOTS+C, meaning w ≥ 2, l ≥ 1, w^l ≥ 2^128, an attainable sum S, and uniform independent digit grinding.
- M3: the PORS+FP clipped occupancy predicate is ≤ 2^−128.
- M4: FORS+C uses risk·2^128 ≤ 2^z with z ≥ a. The study implementation is z = a.
- M5: the exact Octopus chooser is used.
- M6: the caps are signing ≤ 10^7 and H ≤ 450.

These theorems characterise the study's predicate. They are not a full security reduction.
