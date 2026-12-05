import FloorStudy.Model

/-!
# Finite strict-gas envelope for FORS+C

This module only reduces the unbounded FORS+C parameter domain.  It uses the
shared `ForsAdmissible` predicate, so `d = 1`, `k = 1`, all `z >= a`, and
nonminimal full-word WOTS lengths remain in scope.  The risk rows use the
resulting finite envelope separately.
-/

namespace FloorStudy.ForsBounds

open _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e

/-- Complementary WOTS digit sum, called `e` in the exclusion certificate. -/
def deficit (w l s : ℕ) : ℕ := (w - 1) * l - s

/-- The two strict headline cutoffs used by the FORS exclusion certificates. -/
def cutoff : ℕ → ℕ
  | 16 => 127520
  | 20 => 147693
  | _ => 0

/-- The exact strict-gas predicate, deliberately using raw verifier hashes. -/
def StrictGas (p B H : ℕ) : Prop := FloorStudy.trackGas B H < cutoff p

theorem strict16_bytes {B H : ℕ} (hg : StrictGas 16 B H) : B ≤ 3187 := by
  change FloorStudy.trackGas B H < 127520 at hg
  rw [FloorStudy.trackGas_eq_headlineGas, FloorStudy.lt_127520_iff] at hg
  exact hg.1

theorem strict20_bytes {B H : ℕ} (hg : StrictGas 20 B H) : B ≤ 3692 := by
  change FloorStudy.trackGas B H < 147693 at hg
  rw [FloorStudy.trackGas_eq_headlineGas, FloorStudy.lt_147693_iff] at hg
  exact hg.1

/-- The signing cap bounds every permitted extra-zero exponent. -/
theorem z_le_22 {p d u k a z w l s : ℕ}
    (ha : FloorStudy.ForsAdmissible p d u k a z w l s) : z ≤ 22 := by
  rcases ha with ⟨hd,hu,hk,hapos,haz,hw,hl,cap,live,sign,ver,risk⟩
  have hterm : 2 * 2^z ≤ 10000000 := by
    unfold FloorStudy.forsSigning ForsRisk.forsSign at sign
    omega
  by_contra hz
  have hz' : 23 ≤ z := by omega
  have hp : 2^23 ≤ 2^z := Nat.pow_le_pow_right (by decide) hz'
  norm_num at hp
  omega

/-- The raw-hash cap bounds the complementary digit sum without assuming a
minimal length or a power-of-two radix. -/
theorem deficit_le_445 {p d u k a z w l s : ℕ}
    (ha : FloorStudy.ForsAdmissible p d u k a z w l s) : deficit w l s ≤ 445 := by
  rcases ha with ⟨hd,hu,hk,hapos,haz,hw,hl,cap,live,sign,ver,risk⟩
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp live
  have hdigit (i : Fin l) : (x.val i).val ≤ w - 1 := by
    exact Nat.le_pred_of_lt (x.val i).isLt
  have hsum : s ≤ l * (w - 1) := by
    rw [← x.property]
    calc
      (∑ i : Fin l, (x.val i).val) ≤ ∑ _i : Fin l, (w - 1) :=
        Finset.sum_le_sum fun i _ ↦ hdigit i
      _ = l * (w - 1) := by simp
  have hsum' : s ≤ (w - 1) * l := by simpa [Nat.mul_comm] using hsum
  unfold FloorStudy.forsVerifier ForsRisk.forsVerify ForsRisk.leafWords at ver
  have hmul : (w - 1) * l - s + 2 ≤ d * ((w - 1) * l - s + 2) :=
    Nat.le_mul_of_pos_left _ hd
  have hdu : 1 ≤ d * u := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  unfold deficit
  omega

/-- Full-word capacity gives the radix/length product bound used by all tails. -/
theorem length_radix_ge_243 {p d u k a z w l s : ℕ}
    (ha : FloorStudy.ForsAdmissible p d u k a z w l s) : 243 ≤ l * w := by
  rcases ha with ⟨_,_,_,_,_,hw,_,cap,_,_,_,_⟩
  exact capacity_chain hw cap

/-- A live WOTS layer has enough words to pay for the rounded number of attempts. -/
theorem capacity_le_attempts_mul_card {w l s : ℕ}
    (live : 0 < Fintype.card (PorsRadix.layer w l s)) :
    w^l ≤ PorsRadix.attempts w l s * Fintype.card (PorsRadix.layer w l s) := by
  unfold PorsRadix.attempts
  rw [← Nat.ceilDiv_eq_add_pred_div]
  simpa [Nat.mul_comm] using (ceilDiv_le_iff_le_mul live).mp (le_refl _)

/-- The WOTS layer is bounded by unrestricted compositions in the deficit. -/
theorem layer_le_compositions {w l s : ℕ} (hl : 0 < l) :
    Fintype.card (PorsRadix.layer w l s) ≤
      (deficit w l s + (l - 1)).choose (l - 1) := by
  have h := PorsRadix.layer_bound w l s hl
  change Fintype.card (PorsRadix.layer w l s) ≤
    (l + ((w - 1) * l - s) - 1).choose (l - 1) at h
  have e : l + ((w - 1) * l - s) - 1 = deficit w l s + (l - 1) := by
    unfold deficit
    omega
  simpa [e] using h

/-- The key composition relaxation: no candidate can have more WOTS words
than its signing budget times the unrestricted composition count. -/
theorem capacity_le_signing_compositions {p d u k a z w l s : ℕ}
    (ha : FloorStudy.ForsAdmissible p d u k a z w l s) :
    w^l ≤ FloorStudy.forsSigning d u k a z w l s *
      (deficit w l s + (l - 1)).choose (l - 1) := by
  rcases ha with ⟨hd,hu,hk,hapos,haz,hw,hl,cap,live,sign,ver,risk⟩
  have hattempts : PorsRadix.attempts w l s ≤ FloorStudy.forsSigning d u k a z w l s := by
    unfold FloorStudy.forsSigning ForsRisk.forsSign
    have hbase : PorsRadix.attempts w l s ≤
        2^u * (l*w + 2) - 1 + PorsRadix.attempts w l s := by omega
    have hmul : 2^u * (l*w + 2) - 1 + PorsRadix.attempts w l s ≤
        d * (2^u * (l*w + 2) - 1 + PorsRadix.attempts w l s) :=
      Nat.le_mul_of_pos_left _ hd
    omega
  calc
    w^l ≤ PorsRadix.attempts w l s * Fintype.card (PorsRadix.layer w l s) :=
      capacity_le_attempts_mul_card live
    _ ≤ FloorStudy.forsSigning d u k a z w l s *
        (deficit w l s + (l - 1)).choose (l - 1) :=
      Nat.mul_le_mul hattempts (layer_le_compositions hl)

/-- A cap-only form of the composition relaxation, suitable for rejecting a
whole length/radix tail before examining any target sum. -/
theorem capacity_le_cap_compositions {p d u k a z w l s : ℕ}
    (ha : FloorStudy.ForsAdmissible p d u k a z w l s) :
    w^l ≤ 10000000 * (deficit w l s + (l - 1)).choose (l - 1) :=
  (capacity_le_signing_compositions ha).trans
    (Nat.mul_le_mul_right _ (by
      rcases ha with ⟨_,_,_,_,_,_,_,_,_,sign,_,_⟩
      exact sign))

/-- Least radices for the only short lengths which need to be ruled out. -/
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

private theorem shortRadix_predecessor (l : ℕ) (hl : 0 < l) (hs : l ≤ 18) :
    (shortRadix l - 1)^l < 2^128 := by
  interval_cases l <;> norm_num [shortRadix] at *

set_option maxRecDepth 100000 in
private theorem shortRadix_composition (l : ℕ) (hl : 0 < l) (hs : l ≤ 18) :
    10000000 * (445 + (l - 1)).choose (l - 1) < (shortRadix l)^l := by
  interval_cases l <;> norm_num [shortRadix] at * <;> decide

private theorem shortRadix_le_of_capacity {w l : ℕ} (hl : 0 < l) (hs : l ≤ 18)
    (cap : 2^128 ≤ w^l) : shortRadix l ≤ w := by
  by_contra hn
  have hw : w ≤ shortRadix l - 1 := by omega
  have hp : w^l ≤ (shortRadix l - 1)^l := Nat.pow_le_pow_left hw l
  exact (not_lt_of_ge cap) (hp.trans_lt (shortRadix_predecessor l hl hs))

/-- The directed composition relaxation excludes every full-capacity length
below 19; this is the finite numeric step behind the certificate tails. -/
theorem length_ge_19 {p d u k a z w l s : ℕ}
    (ha : FloorStudy.ForsAdmissible p d u k a z w l s) : 19 ≤ l := by
  have hcomp := capacity_le_cap_compositions ha
  have hdef := deficit_le_445 ha
  rcases ha with ⟨hd,hu,hk,hapos,haz,hw,hl,cap,live,sign,ver,risk⟩
  by_contra hn
  have hs : l ≤ 18 := by omega
  have hradix := shortRadix_le_of_capacity hl hs cap
  have hchoose : (deficit w l s + (l - 1)).choose (l - 1) ≤
      (445 + (l - 1)).choose (l - 1) :=
    Nat.choose_le_choose _ (Nat.add_le_add_right hdef _)
  have hsmall : w^l < (shortRadix l)^l :=
    lt_of_le_of_lt (hcomp.trans (Nat.mul_le_mul_left _ hchoose))
      (shortRadix_composition l hl hs)
  exact (not_lt_of_ge (Nat.pow_le_pow_left hradix l)) hsmall

private theorem tree_core_le_cap {p d u k a z w l s : ℕ}
    (ha : FloorStudy.ForsAdmissible p d u k a z w l s) :
    d * (2^u * 245 - 1) ≤ 10000000 := by
  rcases ha with ⟨hd,hu,hk,hapos,haz,hw,hl,cap,live,sign,ver,risk⟩
  have hlw := length_radix_ge_243 ⟨hd,hu,hk,hapos,haz,hw,hl,cap,live,sign,ver,risk⟩
  have hinside : 2^u * 245 - 1 ≤ 2^u * (l*w + 2) - 1 := by
    have := Nat.mul_le_mul_left (2^u) (show 245 ≤ l*w+2 by omega)
    omega
  have hmul := Nat.mul_le_mul_left d hinside
  have htree : d * (2^u * (l*w + 2) - 1) ≤
      d * (2^u * (l*w + 2) - 1 + PorsRadix.attempts w l s) :=
    Nat.mul_le_mul_left d (Nat.le_add_right _ _)
  unfold FloorStudy.forsSigning ForsRisk.forsSign at sign
  omega

private theorem u_le_15 {p d u k a z w l s : ℕ}
    (ha : FloorStudy.ForsAdmissible p d u k a z w l s) : u ≤ 15 := by
  have hcore := tree_core_le_cap ha
  rcases ha with ⟨hd,hu,hk,hapos,haz,hw,hl,cap,live,sign,ver,risk⟩
  have hplain : 2^u * 245 - 1 ≤ d * (2^u * 245 - 1) :=
    Nat.le_mul_of_pos_left _ hd
  by_contra hn
  have hu' : 16 ≤ u := by omega
  have hp : 2^16 ≤ 2^u := Nat.pow_le_pow_right (by decide) hu'
  norm_num at hp
  omega

private theorem height16_numeric {d u : ℕ} (hd : 0 < d) (hu : 0 < u)
    (hbyte : 32 + 4*d + 16*(d*u + d*19) ≤ 3187)
    (hcore : d * (2^u * 245 - 1) ≤ 10000000) (ub : u ≤ 15) : d*u ≤ 72 := by
  have hdu : d ≤ d*u := Nat.le_mul_of_pos_right d hu
  have db : d ≤ 9 := by omega
  interval_cases d <;> interval_cases u <;> norm_num at *

private theorem height20_numeric {d u : ℕ} (hd : 0 < d) (hu : 0 < u)
    (hbyte : 32 + 4*d + 16*(d*u + d*19) ≤ 3692)
    (hcore : d * (2^u * 245 - 1) ≤ 10000000) (ub : u ≤ 15) : d*u ≤ 84 := by
  have hdu : d ≤ d*u := Nat.le_mul_of_pos_right d hu
  have db : d ≤ 11 := by omega
  interval_cases d <;> interval_cases u <;> norm_num at *

private theorem byte_lower {p d u k a z w l s B : ℕ}
    (ha : FloorStudy.ForsAdmissible p d u k a z w l s)
    (hl : 19 ≤ l) (hB : FloorStudy.forsBytes d u k a l ≤ B) :
    32 + 4*d + 16*(d*u + d*19) ≤ B := by
  rcases ha with ⟨hd,hu,hk,hapos,haz,hw,hl',cap,live,sign,ver,risk⟩
  have hdl : d*19 ≤ d*l := Nat.mul_le_mul_left d hl
  unfold FloorStudy.forsBytes ForsRisk.forsBytes ForsRisk.leafWords at hB
  omega

/-- The q=2^16 strict envelope has height at most 72. -/
theorem strict16_height_le_72 {d u k a z w l s : ℕ}
    (ha : FloorStudy.ForsAdmissible 16 d u k a z w l s)
    (hg : StrictGas 16 (FloorStudy.forsBytes d u k a l)
      (FloorStudy.forsVerifier d u k a w l s)) : d*u ≤ 72 := by
  rcases ha with ⟨hd,hu,hk,hapos,haz,hw,hl,cap,live,sign,ver,risk⟩
  let adm : FloorStudy.ForsAdmissible 16 d u k a z w l s :=
    ⟨hd,hu,hk,hapos,haz,hw,hl,cap,live,sign,ver,risk⟩
  exact height16_numeric hd hu (byte_lower adm (length_ge_19 adm) (strict16_bytes hg))
    (tree_core_le_cap adm) (u_le_15 adm)

/-- The q=2^20 strict envelope has height at most 84. -/
theorem strict20_height_le_84 {d u k a z w l s : ℕ}
    (ha : FloorStudy.ForsAdmissible 20 d u k a z w l s)
    (hg : StrictGas 20 (FloorStudy.forsBytes d u k a l)
      (FloorStudy.forsVerifier d u k a w l s)) : d*u ≤ 84 := by
  rcases ha with ⟨hd,hu,hk,hapos,haz,hw,hl,cap,live,sign,ver,risk⟩
  let adm : FloorStudy.ForsAdmissible 20 d u k a z w l s :=
    ⟨hd,hu,hk,hapos,haz,hw,hl,cap,live,sign,ver,risk⟩
  exact height20_numeric hd hu (byte_lower adm (length_ge_19 adm) (strict20_bytes hg))
    (tree_core_le_cap adm) (u_le_15 adm)

/-- A convenient projection of every q=2^16 strict-gas candidate. -/
theorem strict16_envelope {d u k a z w l s : ℕ}
    (ha : FloorStudy.ForsAdmissible 16 d u k a z w l s)
    (hg : StrictGas 16 (FloorStudy.forsBytes d u k a l)
      (FloorStudy.forsVerifier d u k a w l s)) :
    FloorStudy.forsBytes d u k a l ≤ 3187 ∧ z ≤ 22 ∧
      deficit w l s ≤ 445 ∧ 19 ≤ l ∧ 243 ≤ l*w ∧ d*u ≤ 72 :=
  ⟨strict16_bytes hg, z_le_22 ha, deficit_le_445 ha, length_ge_19 ha,
    length_radix_ge_243 ha, strict16_height_le_72 ha hg⟩

/-- A convenient projection of every q=2^20 strict-gas candidate. -/
theorem strict20_envelope {d u k a z w l s : ℕ}
    (ha : FloorStudy.ForsAdmissible 20 d u k a z w l s)
    (hg : StrictGas 20 (FloorStudy.forsBytes d u k a l)
      (FloorStudy.forsVerifier d u k a w l s)) :
    FloorStudy.forsBytes d u k a l ≤ 3692 ∧ z ≤ 22 ∧
      deficit w l s ≤ 445 ∧ 19 ≤ l ∧ 243 ≤ l*w ∧ d*u ≤ 84 :=
  ⟨strict20_bytes hg, z_le_22 ha, deficit_le_445 ha, length_ge_19 ha,
    length_radix_ge_243 ha, strict20_height_le_84 ha hg⟩

end FloorStudy.ForsBounds
