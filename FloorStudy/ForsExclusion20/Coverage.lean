import FloorStudy.ForsExclusion20.Bounds

namespace FloorStudy.ForsExclusion20

open ForsBounds ForsRows20 ForsRiskBounds
open _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e

def maxZeroes (d u k a : ℕ) : ℕ :=
  Nat.log2 ((10000000 - (fixed d u k a 0 243 - 2 + d)) / 2)

/-- Necessary conditions for a shape before risk is examined. -/
def ShapeFits (d u k a : ℕ) : Prop :=
  19 ≤ maxLength d u k a ∧
  fixed d u k a a 243 + d ≤ 10000000 ∧
  hashes d u k a 0 ≤ hashLimit (forsBytes d u k a 19) ∧
  2^128 ≤ budget d u k a a 243 *
    compositions (deficitLimit d u k a 19) (maxLength d u k a - 1)

instance (d u k a : ℕ) : Decidable (ShapeFits d u k a) := by
  unfold ShapeFits
  infer_instance

theorem shape_fits {d u k a z w l s : ℕ}
    (ha : ForsAdmissible 20 d u k a z w l s)
    (hg : StrictGas 20 (forsBytes d u k a l) (forsVerifier d u k a w l s)) :
    ShapeFits d u k a := by
  obtain ⟨hb, _, _, hl, hp, _⟩ := strict20_envelope ha hg
  obtain ⟨hd, _, _, _, haz, _, hlpos, cap, live, sign, ver, _⟩ := ha
  have hL := length_bound hd hb
  have hs := attempts_budget hd haz hp sign
  have hpos := attempts_pos cap live
  have hdpos := Nat.mul_le_mul_left d hpos
  rw [Nat.mul_one] at hdpos
  have hh : hashes d u k a 0 ≤ forsVerifier d u k a w l s :=
    Nat.add_le_add_left (Nat.mul_le_mul_left d (by omega)) _
  have hlimit := gas_hashLimit hg ver
  have hB := bytes_mono d u k a hl
  have hm : hashLimit (forsBytes d u k a l) ≤ hashLimit (forsBytes d u k a 19) := by
    unfold hashLimit
    exact min_le_min le_rfl (Nat.div_le_div_right (by omega))
  have hc := radix_composition hlpos live hs.1 (deficit_bound hd hl hg ver) hL
  rw [← compositions_eq] at hc
  exact ⟨hl.trans hL, by omega, hh.trans (hlimit.trans hm), cap.trans hc⟩

theorem zeroes_bound {d u k a z w l s : ℕ}
    (ha : ForsAdmissible 20 d u k a z w l s) : z ≤ maxZeroes d u k a := by
  have hp := length_radix_ge_243 ha
  obtain ⟨hd, _, _, _, _, _, _, cap, live, sign, _, _⟩ := ha
  have hs := (attempts_budget hd (le_refl z) hp sign).2
  have hmul := Nat.mul_le_mul_left d (attempts_pos cap live)
  rw [Nat.mul_one] at hmul
  unfold maxZeroes
  generalize hv : (10000000 - (fixed d u k a 0 243 - 2 + d)) / 2 = n
  have hn : 2^z ≤ n := by
    unfold fixed at hv hs
    simp only [pow_zero, Nat.mul_one] at hv
    omega
  have hpos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn
  exact (Nat.le_log2 hpos.ne').mpr hn

/-- The bounded search covers d, u and k; positivity supplies the lower endpoints. -/
theorem search_bounds {d u k a z w l s : ℕ}
    (ha : ForsAdmissible 20 d u k a z w l s)
    (hg : StrictGas 20 (forsBytes d u k a l) (forsVerifier d u k a w l s)) :
    d ≤ 11 ∧ u ≤ 15 ∧ k ≤ 114 ∧ a ≤ 22 := by
  obtain ⟨hb, hz, _, hl, hp, _⟩ := strict20_envelope ha hg
  obtain ⟨hd, hu, _, hapos, haz, _, _, _, _, sign, _, _⟩ := ha
  have hdl := Nat.mul_le_mul_left d hl
  have hdu := Nat.mul_le_mul_left d (show 1 ≤ u by omega)
  have hdl' := Nat.mul_le_mul_right l (show 1 ≤ d by omega)
  have hF := Nat.mul_le_mul_left (k-1) (show 2 ≤ a+1 by omega)
  simp only [Nat.mul_one, Nat.one_mul] at hdu hdl'
  unfold forsBytes ForsRisk.forsBytes ForsRisk.leafWords at hb
  refine ⟨by omega, ?_, by omega, haz.trans hz⟩
  have hs := (attempts_budget hd (le_refl z) hp sign).2
  have hcore : 2^u * 245 - 1 ≤ d * (2^u * 245 - 1) :=
    Nat.le_mul_of_pos_left _ hd
  unfold fixed at hs
  change 2^u * (243+2) - 1 ≤ d * (2^u * (243+2) - 1) at hcore
  by_contra h
  have hpow : 2^16 ≤ 2^u := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hpow
  omega

def Matches (d u k a : ℕ) (i : Fin 25) : Prop :=
  d = (terminal i).d ∧ u = (terminal i).u ∧
    k = (terminal i).k ∧ a = (terminal i).a

instance (d u k a : ℕ) (i : Fin 25) : Decidable (Matches d u k a i) := by
  unfold Matches
  infer_instance

def candidateCorners (d u k : ℕ) : List Corner :=
  corners.filter fun r => decide (d*u ≤ r.h ∧ k-1 ≤ r.m)

def shapeCovered (d u k a : ℕ) (cs : List Corner) : Bool :=
  !decide (ShapeFits d u k a) ||
    cs.any (fun r => decide (a ≤ r.a ∧ maxZeroes d u k a ≤ r.z)) ||
    (List.finRange 25).any (fun i => decide (Matches d u k a i))

def pairCovered (d u : ℕ) : Bool :=
  (List.range' 2 113).all fun k =>
    let cs := candidateCorners d u k
    (List.range' 1 22).all fun a => shapeCovered d u k a cs

theorem covered_terminal {d u k a z w l s : ℕ}
    (ha : ForsAdmissible 20 d u k a z w l s)
    (hg : StrictGas 20 (forsBytes d u k a l) (forsVerifier d u k a w l s))
    (hk : 2 ≤ k) (hc : pairCovered d u = true) :
    ∃ i, Matches d u k a i := by
  have hf := shape_fits ha hg
  have hz := zeroes_bound ha
  obtain ⟨_, _, hK, hA⟩ := search_bounds ha hg
  obtain ⟨_, _, hkpos, hapos, _, _, _, _, _, _, _, secure⟩ := ha
  have hkMem : k ∈ List.range' 2 113 := List.mem_range'_1.mpr ⟨hk, by omega⟩
  have haMem : a ∈ List.range' 1 22 := List.mem_range'_1.mpr ⟨hapos, by omega⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc k hkMem) a haMem
  simp only [shapeCovered, hf, decide_true, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨r, hr, har, hzr⟩ | ⟨i, _, hi⟩
  · have hmem := List.mem_filter.mp hr
    have hs := of_decide_eq_true hmem.2
    obtain ⟨n, hn, eq⟩ := List.getElem_of_mem hmem.1
    let i : Fin 264 := ⟨n, corners_length ▸ hn⟩
    change corner i = r at eq
    subst r
    exact False.elim (corner_reject i hkpos hs.1 hs.2 har (hz.trans hzr) secure)
  · exact ⟨i, hi⟩

end FloorStudy.ForsExclusion20
