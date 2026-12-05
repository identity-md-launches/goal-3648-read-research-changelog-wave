# FloorStudy.PorsBounds — PORS+FP pruning rules (Track 1 full-word kernel)

Deterministic implications shared by `certificates/pors-exclusion/q16` (G < 127,520) and
`q20` (G < 147,693), proved from the unchanged `FloorStudy.PorsAdmissible` (Model.lean, on the
credited prior proof Prior.lean by Hrishikesh Huilgolkar) and `FloorStudy.trackGas` (exact
nearest-even rounding, raw H). There are no a-priori bounds: all d,u ≥ 1 (every d ∣ h, d = 1 included),
all k,a ≥ 1, all w ≥ 2 and l with w^l ≥ 2^128, every attainable digit sum, and the exact chooser.

Check: `python3 -B floorcheck/run.py FloorStudy.PorsBounds.Probe` (exit 0, 11 probes, axioms
⊆ {propext, Classical.choice, Quot.sound}).

Main exports (namespace `FloorStudy.PorsBounds`, `start k a = (k-1)a ∸ 22`, `deficit = (w-1)l ∸ s`):
- chooser: `choice_window`, `accepts_or_fallback`, `first_accept`, `le_of_accept`, `fallback`,
  `fallback_none`, `start_empty`, `work_pos` (1 ≤ cost);
- WOTS: `sum_le_of_live`, `radix_le_attempts`, `capacity_le_attempts_comp`
  (w^l ≤ attempts·C(Dx+l-1,l-1) for D ≤ Dx), `capacity_le_cap_compositions`;
- signer and raw H: `signer_lower`, `attempts_room`, `a_le_21`, `tree_core`, `u_le_15`,
  `length_radix_ge_243`, `length_ge_19`, `deficit_le_445`, `verifier_ge_min`, `verifier_eq`;
- strict cuts: `strict_bytes16/20`, `strict_iff`, `strict16_envelope` (B ≤ 3187, k+m ≤ 176,
  d ≤ 9, l ≤ 194, du ≤ 176, …), `strict20_envelope` (B ≤ 3692, k+m ≤ 208, d ≤ 11, l ≤ 226,
  du ≤ 208, …);
- endpoint-checked monotone tails: `not_strict_of_le`, `gas_reject_lower` (monotone in d,u,k,a,l),
  `length_gas_tail`, `deficit_gas_tail`, `slb`/`slb_mono`/`slb_le_signing`/`radix_tail`
  (radix/deficit signing tail), `capacity_tail`, `empty_layer`, `risk_tail` (via `risk_antitone`).

These results describe the study's predicate. They are not a full security reduction.
