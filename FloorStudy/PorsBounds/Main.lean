import FloorStudy.Model
import FloorStudy.ForsBounds.Main

/-!
# Deterministic PORS+FP pruning rules for the strict-gas exclusion certificates

This module proves, from the unchanged `FloorStudy.PorsAdmissible` predicate of
`FloorStudy/Model.lean` (built on the credited prior proof `FloorStudy/Prior.lean`
by Hrishikesh Huilgolkar), the implications shared by the PORS+FP exclusion
certificates `certificates/pors-exclusion/q16` (cut 127,520) and `.../q20`
(cut 147,693).  No parameter is restricted a priori: every `d,u ≥ 1` (so every
divisor `d ∣ h`, including `d = 1`), every `k,a ≥ 1`, every radix `w ≥ 2`, every
full-word length `l` with `w^l ≥ 2^128`, every attainable digit sum and the exact
Octopus chooser `PorsModel.choice`.  The gas metric is `FloorStudy.trackGas` with
exact nearest-even rounding applied to the raw verifier hash count.

Contents.
* chooser window: `start ≤ m ≤ start+19`, supported start (`0 < count … start`),
  first-acceptance, 20th-cutoff fallback, positive work (`1 ≤ cost`);
* WOTS facts: `s ≤ (w-1)l`, `w ≤ attempts`, `w^l ≤ attempts · C(D+l-1,l-1)`;
* signer decomposition and bounds `a ≤ 21`, `u ≤ 15`, `243 ≤ l·w`, `19 ≤ l`;
* raw-H bounds `deficit ≤ 445`, `Hmin ≤ H`;
* strict byte cuts and the resulting envelopes on `k, m, d, l`;
* monotone reject tests checked at one endpoint: a byte/raw-H gas test monotone in
  every coordinate (`gas_reject_lower`, the length tail `length_gas_tail`, the
  deficit tail `deficit_gas_tail`), the radix/deficit signing tail
  (`slb`, `slb_mono`, `slb_le_signing`, `radix_tail`), the risk tail
  (`risk_tail`), and the empty-start chooser rejection (`start_empty`).

The theorem characterises the study's predicate, not a full security reduction.
-/

namespace FloorStudy.PorsBounds

open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd
open _root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85

/-- Re-export of the strict cut used by both exclusion families. -/
abbrev StrictGas (p B H : ℕ) : Prop := FloorStudy.ForsBounds.StrictGas p B H

abbrev cutoff (p : ℕ) : ℕ := FloorStudy.ForsBounds.cutoff p

/-- Chooser start `b = (k-1)a ∸ 22`. -/
def start (k a : ℕ) : ℕ := (k - 1) * a - 22

/-- Complementary WOTS digit sum `D = (w-1)l ∸ s`. -/
def deficit (w l s : ℕ) : ℕ := (w - 1) * l - s

/-- Exact Octopus count used by the chooser. -/
abbrev cnt (k a j : ℕ) : ℕ := PorsCdf.count (FloorStudy.porsTree k a) k j

/-- The chooser's acceptance test at `j`. -/
abbrev acc (d u k a w l s j : ℕ) : Prop :=
  PorsModel.accepts (FloorStudy.porsTree k a) d u k a w l s j

/-- The exact grinding work. -/
abbrev work (k a m : ℕ) : ℕ := PorsModel.cost (FloorStudy.porsTree k a) k a m

/-! ## The chooser -/

section chooser
variable {p d u k a w l s m : ℕ}

theorem choice_of (h : FloorStudy.PorsAdmissible p d u k a w l s m) :
    PorsModel.choice (FloorStudy.porsTree k a) d u k a w l s m := h.2.2.2.2.2.2.2.2.1

/-- Chooser window and supported start. -/
theorem choice_window (h : FloorStudy.PorsAdmissible p d u k a w l s m) :
    start k a ≤ m ∧ m ≤ start k a + 19 ∧ 0 < cnt k a (start k a) ∧ 0 < cnt k a m := by
  obtain ⟨h1, h2, h3, -, -⟩ := choice_of h
  exact ⟨h1, h2, h3, lt_of_lt_of_le h3 (TermPors.counts_mono _ _ h1)⟩

/-- Either `m` accepts or it is the twentieth cutoff `start + 19`. -/
theorem accepts_or_fallback (h : FloorStudy.PorsAdmissible p d u k a w l s m) :
    acc d u k a w l s m ∨ m = start k a + 19 := (choice_of h).2.2.2.1

/-- Nothing in `[start, m)` accepts. -/
theorem first_accept (h : FloorStudy.PorsAdmissible p d u k a w l s m) {j : ℕ}
    (hj : start k a ≤ j) (hjm : j < m) : ¬ acc d u k a w l s j :=
  (choice_of h).2.2.2.2 j hj hjm

/-- The chosen `m` is at most any accepting cutoff in the window. -/
theorem le_of_accept (h : FloorStudy.PorsAdmissible p d u k a w l s m) {j : ℕ}
    (hj : start k a ≤ j) (hacc : acc d u k a w l s j) : m ≤ j := by
  by_contra hn
  exact first_accept h hj (by omega) hacc

/-- The 20th-cutoff fallback: if no cutoff in `[start, start+18]` accepts then
`m = start + 19`. -/
theorem fallback (h : FloorStudy.PorsAdmissible p d u k a w l s m)
    (none : ∀ j, start k a ≤ j → j ≤ start k a + 18 → ¬ acc d u k a w l s j) :
    m = start k a + 19 := by
  obtain ⟨h1, h2, -, -⟩ := choice_window h
  rcases accepts_or_fallback h with hacc | hm
  · by_contra hne
    exact none m h1 (by omega) hacc
  · exact hm

/-- A fallback choice rejects every accepting cutoff below it. -/
theorem fallback_none (h : FloorStudy.PorsAdmissible p d u k a w l s m)
    (hm : m = start k a + 19) :
    ∀ j, start k a ≤ j → j ≤ start k a + 18 → ¬ acc d u k a w l s j :=
  fun j hj hj' ↦ first_accept h hj (by omega)

/-- An empty count at the start rejects the whole `(k,a)` pair. -/
theorem start_empty (h0 : cnt k a (start k a) = 0) :
    ¬ FloorStudy.PorsAdmissible p d u k a w l s m := by
  intro h
  have := (choice_window h).2.2.1
  omega

/-- Positive work: the exact grinding cost is at least one. -/
theorem work_pos (h : FloorStudy.PorsAdmissible p d u k a w l s m) : 1 ≤ work k a m :=
  PorsModel.pos (choice_of h)

end chooser

/-! ## WOTS layer facts -/

theorem sum_le_of_live {w l s : ℕ} (live : 0 < Fintype.card (PorsRadix.layer w l s)) :
    s ≤ (w - 1) * l := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp live
  have hdigit (i : Fin l) : (x.val i).val ≤ w - 1 := Nat.le_pred_of_lt (x.val i).isLt
  have hsum : s ≤ l * (w - 1) := by
    rw [← x.property]
    calc (∑ i : Fin l, (x.val i).val) ≤ ∑ _i : Fin l, (w - 1) :=
          Finset.sum_le_sum fun i _ ↦ hdigit i
      _ = l * (w - 1) := by simp
  simpa [Nat.mul_comm] using hsum

theorem capacity_le_attempts_mul_card {w l s : ℕ}
    (live : 0 < Fintype.card (PorsRadix.layer w l s)) :
    w^l ≤ PorsRadix.attempts w l s * Fintype.card (PorsRadix.layer w l s) := by
  unfold PorsRadix.attempts
  set c := Fintype.card (PorsRadix.layer w l s)
  have h := Nat.lt_mul_div_succ (w^l + c - 1) live
  rw [Nat.mul_add, Nat.mul_one] at h
  rw [Nat.mul_comm]
  omega

theorem layer_le_compositions {w l s : ℕ} (hl : 0 < l) :
    Fintype.card (PorsRadix.layer w l s) ≤ (deficit w l s + (l - 1)).choose (l - 1) := by
  have h := PorsRadix.layer_bound w l s hl
  have e : l + ((w - 1) * l - s) - 1 = deficit w l s + (l - 1) := by unfold deficit; omega
  rw [e] at h
  exact h

/-- Attempts are at least the radix (the last digit is determined by the others). -/
theorem radix_le_attempts {w l s : ℕ} (hw : 0 < w) (hl : 0 < l)
    (live : 0 < Fintype.card (PorsRadix.layer w l s)) : w ≤ PorsRadix.attempts w l s :=
  _root_.B_5dd2893b54bc1e9f6eee0343a5457b1251d86f7b559d32ce97e38ad6a8dec444.PorsRadix.radix_le_attempts
    w l s hw hl live

/-- Composition relaxation for every deficit below `Dx`. -/
theorem capacity_le_attempts_comp {w l s Dx : ℕ} (hl : 0 < l)
    (live : 0 < Fintype.card (PorsRadix.layer w l s)) (hD : deficit w l s ≤ Dx) :
    w^l ≤ PorsRadix.attempts w l s * (Dx + (l - 1)).choose (l - 1) :=
  (capacity_le_attempts_mul_card live).trans (Nat.mul_le_mul_left _
    ((layer_le_compositions hl).trans (Nat.choose_le_choose _ (by omega))))

/-! ## Signer -/

section signer
variable {p d u k a w l s m : ℕ}

theorem signing_eq :
    FloorStudy.porsSigning d u k a w l s m =
      d * (2^u * (l*w + 2) - 1 + PorsRadix.attempts w l s) + (3 * (k * 2^a) - 1) +
        2 * work k a m := rfl

/-- Signer lower bound with the positive work replaced by one. -/
theorem signer_lower (h : FloorStudy.PorsAdmissible p d u k a w l s m) :
    d * (2^u * (l*w + 2) - 1 + PorsRadix.attempts w l s) + (3 * (k * 2^a) - 1) + 2 ≤
      10000000 := by
  have hw := work_pos h
  have hs : FloorStudy.porsSigning d u k a w l s m ≤ 10000000 := h.2.2.2.2.2.2.2.2.2.1
  rw [signing_eq] at hs
  omega

theorem length_radix_ge_243 (h : FloorStudy.PorsAdmissible p d u k a w l s m) : 243 ≤ l * w :=
  _root_.B_802de09368b9fdcb21646c10bd23f89b4a8571e376fb9a9837542e12339027dd.capacity_chain
    h.2.2.2.2.1 h.2.2.2.2.2.2.1

/-- Width bound: `3k·2^a + 1 ≤ 10^7` forces `a ≤ 21`. -/
theorem a_le_21 (h : FloorStudy.PorsAdmissible p d u k a w l s m) : a ≤ 21 := by
  have hs := signer_lower h
  have hk : 0 < k := h.2.2.1
  have h1 : 2^a ≤ k * 2^a := Nat.le_mul_of_pos_left _ hk
  by_contra hn
  have hp : 2^22 ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hp
  omega

/-- Tree core: `d (245·2^u - 1) ≤ 10^7`. -/
theorem tree_core (h : FloorStudy.PorsAdmissible p d u k a w l s m) :
    d * (2^u * 245 - 1) ≤ 10000000 := by
  have hs := signer_lower h
  have hlw := length_radix_ge_243 h
  have hin : 2^u * 245 - 1 ≤ 2^u * (l*w + 2) - 1 + PorsRadix.attempts w l s := by
    have := Nat.mul_le_mul_left (2^u) (show 245 ≤ l*w + 2 by omega)
    omega
  have := Nat.mul_le_mul_left d hin
  omega

/-- Height bound: `u ≤ 15`. -/
theorem u_le_15 (h : FloorStudy.PorsAdmissible p d u k a w l s m) : u ≤ 15 := by
  have hc := tree_core h
  have hd : 0 < d := h.1
  have hpl : 2^u * 245 - 1 ≤ d * (2^u * 245 - 1) := Nat.le_mul_of_pos_left _ hd
  by_contra hn
  have hp : 2^16 ≤ 2^u := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hp
  omega

/-- The attempts are bounded by the signing room. -/
theorem attempts_room (h : FloorStudy.PorsAdmissible p d u k a w l s m) :
    d * PorsRadix.attempts w l s + d * (2^u * (l*w + 2) - 1) + (3 * (k * 2^a) - 1) + 2 ≤
      10000000 := by
  have hs := signer_lower h
  rw [Nat.mul_add] at hs
  omega

/-- Cap-only composition relaxation. -/
theorem capacity_le_cap_compositions (h : FloorStudy.PorsAdmissible p d u k a w l s m) :
    w^l ≤ 10000000 * (deficit w l s + (l - 1)).choose (l - 1) := by
  have hr := attempts_room h
  have hd : 0 < d := h.1
  have hatt : PorsRadix.attempts w l s ≤ 10000000 := by
    have := Nat.le_mul_of_pos_left (PorsRadix.attempts w l s) hd
    omega
  exact (capacity_le_attempts_comp h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 le_rfl).trans
    (Nat.mul_le_mul_right _ hatt)

end signer

/-! ## Raw verifier hashes -/

section verifier
variable {p d u k a w l s m : ℕ}

theorem verifier_eq :
    FloorStudy.porsVerifier d u k m w l s = 1 + k + m + d * (deficit w l s + 2) + d * u := rfl

/-- `D ≤ 445` from the raw-H cap. -/
theorem deficit_le_445 (h : FloorStudy.PorsAdmissible p d u k a w l s m) :
    deficit w l s ≤ 445 := by
  have hv : FloorStudy.porsVerifier d u k m w l s ≤ 450 := h.2.2.2.2.2.2.2.2.2.2.1
  rw [verifier_eq] at hv
  have hd : 0 < d := h.1
  have hu : 0 < u := h.2.1
  have hk : 0 < k := h.2.2.1
  have h1 : deficit w l s + 2 ≤ d * (deficit w l s + 2) := Nat.le_mul_of_pos_left _ hd
  have h2 : 1 ≤ d * u := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  omega

/-- Minimum raw-H: `D = 0` and `m = start`. -/
theorem verifier_ge_min (h : FloorStudy.PorsAdmissible p d u k a w l s m) :
    1 + k + start k a + 2 * d + d * u ≤ FloorStudy.porsVerifier d u k m w l s := by
  rw [verifier_eq]
  have hm := (choice_window h).1
  have : 2 * d ≤ d * (deficit w l s + 2) := by
    rw [Nat.mul_comm 2 d]; exact Nat.mul_le_mul_left d (by omega)
  omega

end verifier

/-! ## Length -/

/-- Least radices with full capacity for the short lengths. -/
def shortRadix : ℕ → ℕ
  | 1 => 340282366920938463463374607431768211456
  | 2 => 18446744073709551616
  | 3 => 6981463658332
  | 4 => 4294967296
  | 5 => 50859009
  | 6 => 2642246
  | 7 => 319558
  | 8 => 65536
  | 9 => 19113
  | 10 => 7132
  | 11 => 3184
  | 12 => 1626
  | 13 => 921
  | 14 => 566
  | 15 => 371
  | 16 => 256
  | 17 => 185
  | 18 => 139
  | _ => 0

theorem shortRadix_predecessor (l : ℕ) (hl : 0 < l) (hs : l ≤ 18) :
    (shortRadix l - 1)^l < 2^128 := by
  interval_cases l <;> norm_num [shortRadix] at *

set_option maxRecDepth 100000 in
theorem shortRadix_composition (l : ℕ) (hl : 0 < l) (hs : l ≤ 18) :
    10000000 * (445 + (l - 1)).choose (l - 1) < (shortRadix l)^l := by
  interval_cases l <;> norm_num [shortRadix] at * <;> decide

theorem shortRadix_le_of_capacity {w l : ℕ} (hl : 0 < l) (hs : l ≤ 18)
    (cap : 2^128 ≤ w^l) : shortRadix l ≤ w := by
  by_contra hn
  have hw : w ≤ shortRadix l - 1 := by omega
  have hp : w^l ≤ (shortRadix l - 1)^l := Nat.pow_le_pow_left hw l
  exact (not_lt_of_ge cap) (hp.trans_lt (shortRadix_predecessor l hl hs))

/-- Every admissible PORS+FP length is at least 19. -/
theorem length_ge_19 {p d u k a w l s m : ℕ}
    (h : FloorStudy.PorsAdmissible p d u k a w l s m) : 19 ≤ l := by
  have hcomp := capacity_le_cap_compositions h
  have hdef := deficit_le_445 h
  have hl : 0 < l := h.2.2.2.2.2.1
  have cap : 2^128 ≤ w^l := h.2.2.2.2.2.2.1
  by_contra hn
  have hs : l ≤ 18 := by omega
  have hradix := shortRadix_le_of_capacity hl hs cap
  have hchoose : (deficit w l s + (l - 1)).choose (l - 1) ≤ (445 + (l - 1)).choose (l - 1) :=
    Nat.choose_le_choose _ (Nat.add_le_add_right hdef _)
  have hsmall : w^l < (shortRadix l)^l :=
    lt_of_le_of_lt (hcomp.trans (Nat.mul_le_mul_left _ hchoose))
      (shortRadix_composition l hl hs)
  exact (not_lt_of_ge (Nat.pow_le_pow_left hradix l)) hsmall

/-! ## Bytes and strict gas -/

theorem bytes_eq (d u k m l : ℕ) :
    FloorStudy.porsBytes d u k m l = 32 + 16 * (k + m) + 16 * (d * l) + 16 * (d * u) + 4 * d := by
  unfold FloorStudy.porsBytes PorsRadix.bytes
  ring

theorem bytes_mono {d u k m l d' u' k' m' l' : ℕ} (hd : d ≤ d') (hu : u ≤ u') (hk : k ≤ k')
    (hm : m ≤ m') (hl : l ≤ l') :
    FloorStudy.porsBytes d u k m l ≤ FloorStudy.porsBytes d' u' k' m' l' := by
  unfold FloorStudy.porsBytes PorsRadix.bytes
  gcongr

theorem start_mono {k a k' a' : ℕ} (hk : k ≤ k') (ha : a ≤ a') : start k a ≤ start k' a' := by
  unfold start
  have : (k - 1) * a ≤ (k' - 1) * a' := Nat.mul_le_mul (by omega) ha
  omega

theorem strict_bytes16 {B H : ℕ} (hg : StrictGas 16 B H) : B ≤ 3187 :=
  FloorStudy.ForsBounds.strict16_bytes hg

theorem strict_bytes20 {B H : ℕ} (hg : StrictGas 20 B H) : B ≤ 3692 :=
  FloorStudy.ForsBounds.strict20_bytes hg

/-- The strict cut separates into the byte floor and the execution term. -/
theorem strict_iff (p B H : ℕ) :
    StrictGas p B H ↔ 16 * B + FloorStudy.execGas H < cutoff p ∧ 40 * B < cutoff p := by
  show FloorStudy.headlineGas B H < cutoff p ↔ _
  exact FloorStudy.headlineGas_lt_iff B H (cutoff p)

/-- Generic monotone gas rejection: a failure at smaller bytes and raw H rejects. -/
theorem not_strict_of_le {p B H B0 H0 : ℕ} (hB : B0 ≤ B) (hH : H0 ≤ H)
    (h : cutoff p ≤ FloorStudy.trackGas B0 H0) : ¬ StrictGas p B H := by
  intro hs
  have hm : FloorStudy.headlineGas B0 H0 ≤ FloorStudy.headlineGas B H :=
    FloorStudy.headlineGas_mono hB hH
  change FloorStudy.headlineGas B H < cutoff p at hs
  change cutoff p ≤ FloorStudy.headlineGas B0 H0 at h
  omega

/-- Byte/raw-H gas test at lower corners `(d0,u0,k0,a0,l0)`, with `m = start k0 a0`
and `D = 0`; monotone in every coordinate, so it closes every larger tuple. -/
theorem gas_reject_lower {p d u k a w l s m d0 u0 k0 a0 l0 : ℕ}
    (h : FloorStudy.PorsAdmissible p d u k a w l s m)
    (hd : d0 ≤ d) (hu : u0 ≤ u) (hk : k0 ≤ k) (ha : a0 ≤ a) (hl : l0 ≤ l)
    (fail : cutoff p ≤ FloorStudy.trackGas (FloorStudy.porsBytes d0 u0 k0 (start k0 a0) l0)
      (1 + k0 + start k0 a0 + 2 * d0 + d0 * u0)) :
    ¬ StrictGas p (FloorStudy.porsBytes d u k m l) (FloorStudy.porsVerifier d u k m w l s) := by
  have hm := (choice_window h).1
  have hs := start_mono hk ha
  apply not_strict_of_le _ _ fail
  · exact bytes_mono hd hu hk (hs.trans hm) hl
  · have := verifier_ge_min h
    have : d0 * u0 ≤ d * u := Nat.mul_le_mul hd hu
    omega

/-- Length tail: one failing length closes every longer length. -/
theorem length_gas_tail {p d u k a w l s m l0 : ℕ}
    (h : FloorStudy.PorsAdmissible p d u k a w l s m) (hl : l0 ≤ l)
    (fail : cutoff p ≤ FloorStudy.trackGas (FloorStudy.porsBytes d u k (start k a) l0)
      (1 + k + start k a + 2 * d + d * u)) :
    ¬ StrictGas p (FloorStudy.porsBytes d u k m l) (FloorStudy.porsVerifier d u k m w l s) :=
  gas_reject_lower h le_rfl le_rfl le_rfl le_rfl hl fail

/-- Deficit gas tail: raw H is increasing in `D`, so a failure at `D0` closes all `D ≥ D0`. -/
theorem deficit_gas_tail {p B d u k m w l s D0 : ℕ} (hD : D0 ≤ deficit w l s)
    (fail : cutoff p ≤ FloorStudy.trackGas B (1 + k + m + d * (D0 + 2) + d * u)) :
    ¬ StrictGas p B (FloorStudy.porsVerifier d u k m w l s) := by
  apply not_strict_of_le le_rfl _ fail
  rw [verifier_eq]
  have := Nat.mul_le_mul_left d (show D0 + 2 ≤ deficit w l s + 2 by omega)
  omega

/-! ## Radix and deficit signing tails -/

/-- Signer lower bound for radix `w`, with `C` an upper bound for the layer size. -/
def slb (d u k a l C w : ℕ) : ℕ :=
  d * (2^u * (l*w + 2) - 1 + max w ((w^l + C - 1) / C)) + (3 * (k * 2^a) - 1) + 2

/-- The signing lower bound is monotone in the radix. -/
theorem slb_mono {d u k a l C w w' : ℕ} (hw : w ≤ w') : slb d u k a l C w ≤ slb d u k a l C w' := by
  unfold slb
  have h1 : 2^u * (l*w + 2) ≤ 2^u * (l*w' + 2) :=
    Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left l hw; omega)
  have h2 : (w^l + C - 1) / C ≤ (w'^l + C - 1) / C :=
    Nat.div_le_div_right (by have := Nat.pow_le_pow_left hw l; omega)
  have h3 : max w ((w^l + C - 1) / C) ≤ max w' ((w'^l + C - 1) / C) := max_le_max hw h2
  have := Nat.mul_le_mul_left d (show 2^u * (l*w + 2) - 1 + max w ((w^l + C - 1) / C) ≤
    2^u * (l*w' + 2) - 1 + max w' ((w'^l + C - 1) / C) by omega)
  omega

theorem ceil_le {x c t : ℕ} (hc : 0 < c) (h : x ≤ t * c) : (x + c - 1) / c ≤ t := by
  have : (x + c - 1) / c < t + 1 := by
    rw [Nat.div_lt_iff_lt_mul hc, Nat.add_mul, Nat.one_mul]
    omega
  omega

/-- The signing lower bound at the composition bound for `D ≤ Dx`. -/
theorem slb_le_signing {p d u k a w l s m Dx : ℕ}
    (h : FloorStudy.PorsAdmissible p d u k a w l s m) (hD : deficit w l s ≤ Dx) :
    slb d u k a l ((Dx + (l - 1)).choose (l - 1)) w ≤ 10000000 := by
  have hs := signer_lower h
  have hl : 0 < l := h.2.2.2.2.2.1
  have hw : 2 ≤ w := h.2.2.2.2.1
  have live := h.2.2.2.2.2.2.2.1
  have hC : 0 < (Dx + (l - 1)).choose (l - 1) := Nat.choose_pos (by omega)
  have hcap := capacity_le_attempts_comp hl live hD
  have hrad := radix_le_attempts (by omega) hl live
  have hceil := ceil_le hC hcap
  generalize (Dx + (l - 1)).choose (l - 1) = C at hceil ⊢
  have hmax : max w ((w^l + C - 1) / C) ≤ PorsRadix.attempts w l s := max_le hrad hceil
  have := Nat.mul_le_mul_left d (show 2^u * (l*w + 2) - 1 + max w ((w^l + C - 1) / C) ≤
    2^u * (l*w + 2) - 1 + PorsRadix.attempts w l s by omega)
  unfold slb
  omega

/-- Radix/deficit tail: if the signing lower bound at radix `w0` with composition
bound `C(Dx+l-1,l-1)` exceeds the cap, no `w ≥ w0` with `D ≤ Dx` is admissible
(the same test, read at fixed `w`, closes every `D ≤ Dx`). -/
theorem radix_tail {p d u k a w l s m Dx w0 : ℕ} (hw : w0 ≤ w) (hD : deficit w l s ≤ Dx)
    (fail : 10000000 < slb d u k a l ((Dx + (l - 1)).choose (l - 1)) w0) :
    ¬ FloorStudy.PorsAdmissible p d u k a w l s m := by
  intro h
  have := (slb_mono (d := d) (u := u) (k := k) (a := a) (l := l)
    (C := (Dx + (l - 1)).choose (l - 1)) hw).trans (slb_le_signing h hD)
  omega

/-- Capacity tail: radices below the least full radix fail. -/
theorem capacity_tail {p d u k a w l s m w1 : ℕ} (hw : w ≤ w1) (fail : w1^l < 2^128) :
    ¬ FloorStudy.PorsAdmissible p d u k a w l s m := by
  intro h
  have := Nat.pow_le_pow_left hw l
  have cap : 2^128 ≤ w^l := h.2.2.2.2.2.2.1
  omega

/-- An empty layer: digit sums above `(w-1)l` are rejected. -/
theorem empty_layer {p d u k a w l s m : ℕ} (hs : (w - 1) * l < s) :
    ¬ FloorStudy.PorsAdmissible p d u k a w l s m := by
  intro h
  have := sum_le_of_live h.2.2.2.2.2.2.2.1
  omega

/-! ## Risk tail -/

/-- Certified excess risk at height `H0` rejects every `d*u ≤ H0` at that `(k,a)`. -/
theorem risk_tail {p d u k a w l s m H0 : ℕ} (hh : d * u ≤ H0)
    (bad : 1 / (2:ℚ)^128 <
      _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsOrder.expectation
        p H0 k a) :
    ¬ FloorStudy.PorsAdmissible p d u k a w l s m := by
  intro h
  have hk : 0 < k := h.2.2.1
  have hr := h.2.2.2.2.2.2.2.2.2.2.2
  have hm := _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsOrder.risk_antitone
    p (d*u) H0 k k a a hk hh le_rfl le_rfl
  linarith

/-! ## Strict envelopes -/

theorem envelope_core {p d u k a w l s m : ℕ} (h : FloorStudy.PorsAdmissible p d u k a w l s m) :
    a ≤ 21 ∧ u ≤ 15 ∧ 19 ≤ l ∧ 243 ≤ l * w ∧ deficit w l s ≤ 445 ∧
      start k a ≤ m ∧ m ≤ start k a + 19 ∧ 1 ≤ work k a m :=
  ⟨a_le_21 h, u_le_15 h, length_ge_19 h, length_radix_ge_243 h, deficit_le_445 h,
    (choice_window h).1, (choice_window h).2.1, work_pos h⟩

private theorem bytes_env {d u k m l Bmax : ℕ} (hu : 0 < u) (hl : 19 ≤ l)
    (hB : FloorStudy.porsBytes d u k m l ≤ Bmax) :
    32 + 16 * (k + m) + 324 * d ≤ Bmax ∧ 32 + 16 * (k + m) + 16 * (d * l) + 20 * d ≤ Bmax ∧
      32 + 16 * (k + m) + 16 * (d * u) + 308 * d ≤ Bmax := by
  rw [bytes_eq] at hB
  have h1 : d * 19 ≤ d * l := Nat.mul_le_mul_left d hl
  have h2 : d ≤ d * u := Nat.le_mul_of_pos_right d hu
  omega

/-- q = 2^16 strict envelope. -/
theorem strict16_envelope {d u k a w l s m : ℕ}
    (h : FloorStudy.PorsAdmissible 16 d u k a w l s m)
    (hg : StrictGas 16 (FloorStudy.porsBytes d u k m l) (FloorStudy.porsVerifier d u k m w l s)) :
    FloorStudy.porsBytes d u k m l ≤ 3187 ∧ k + m ≤ 176 ∧ d ≤ 9 ∧ l ≤ 194 ∧ d * u ≤ 176 ∧
      a ≤ 21 ∧ u ≤ 15 ∧ 19 ≤ l ∧ 243 ≤ l * w ∧ deficit w l s ≤ 445 ∧
      start k a ≤ m ∧ m ≤ start k a + 19 := by
  have hB := strict_bytes16 hg
  have hd : 0 < d := h.1
  have hu : 0 < u := h.2.1
  have hl := length_ge_19 h
  obtain ⟨e1, e2, e3⟩ := bytes_env hu hl hB
  have hdl : l ≤ d * l := Nat.le_mul_of_pos_left l hd
  have hk : 0 < k := h.2.2.1
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ := envelope_core h
  exact ⟨hB, by omega, by omega, by omega, by omega, c1, c2, c3, c4, c5, c6, c7⟩

/-- q = 2^20 strict envelope. -/
theorem strict20_envelope {d u k a w l s m : ℕ}
    (h : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hg : StrictGas 20 (FloorStudy.porsBytes d u k m l) (FloorStudy.porsVerifier d u k m w l s)) :
    FloorStudy.porsBytes d u k m l ≤ 3692 ∧ k + m ≤ 208 ∧ d ≤ 11 ∧ l ≤ 226 ∧ d * u ≤ 208 ∧
      a ≤ 21 ∧ u ≤ 15 ∧ 19 ≤ l ∧ 243 ≤ l * w ∧ deficit w l s ≤ 445 ∧
      start k a ≤ m ∧ m ≤ start k a + 19 := by
  have hB := strict_bytes20 hg
  have hd : 0 < d := h.1
  have hu : 0 < u := h.2.1
  have hl := length_ge_19 h
  obtain ⟨e1, e2, e3⟩ := bytes_env hu hl hB
  have hdl : l ≤ d * l := Nat.le_mul_of_pos_left l hd
  have hk : 0 < k := h.2.2.1
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -⟩ := envelope_core h
  exact ⟨hB, by omega, by omega, by omega, by omega, c1, c2, c3, c4, c5, c6, c7⟩

end FloorStudy.PorsBounds
