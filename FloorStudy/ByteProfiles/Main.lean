import FloorStudy.Model

namespace FloorStudy.ByteProfiles

open Finset
open B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsOctopus
open B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsCdf
open B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsCapacity (height leaves)
open B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix
open B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.TermPors
open B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel
open B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa
open B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsOrder

-- The concrete chooser and risk bridges below follow Huilgolkar's private
-- PorsUpper proofs in Prior.lean. Count the two selected cutoffs with the
-- published packed-CDF identity and reuse the published predecessor counts.
private theorem subsets16 : count (tree 9 13) 9 83=548413957504506183422573325328384 := by
  change count shape16 9 83=_
  have h := correct shape16 9 83 154 (2^156)
    (by simp [shape16,height,full_height]) (by decide) (by simp [shape16,leaves,full_leaves])
  rw [←h]
  simp only [shape16,pack,pack_full]
  decide +kernel

private theorem subsets20 : count (tree 8 16) 8 95=368856360913341826384007936050397184 := by
  change count (full 19) 8 95=_
  have h := correct (full 19) 8 95 153 (2^162)
    (by rw [full_height];decide) (by decide) (by rw [full_leaves];decide)
  rw [← h, pack_full]
  decide +kernel

private theorem start20_positive : 0<count (tree 8 16) 8 90 := by
  change 0<count (full 19) 8 90
  have h := correct (full 19) 8 90 153 (2^162)
    (by rw [full_height];decide) (by decide) (by rw [full_leaves];decide)
  rw [← h, pack_full]
  decide +kernel

private theorem monotone_accept (T : Shape) (d u k a w l s i j : ℕ) (hi : i≤j)
    (hit : accepts T d u k a w l s i) : accepts T d u k a w l s j := by
  obtain ⟨pos,old⟩ := hit
  have le := counts_mono T k hi
  have npos : 0<binom (k*2^a) k := by
    rw [show binom (k*2^a) k=(k*2^a).choose k by
      rw [Nat.choose_eq_descFactorial_div_factorial];rfl]
    exact Nat.choose_pos (Nat.le_mul_of_pos_right _ (by positivity))
  have form (N v : ℕ) (hn : 0<N) (hv : 0<v) : (N+v-1)/v=(N-1)/v+1 := by
    rw [show N+v-1=N-1+v by omega,Nat.add_div_right _ hv]
  have costLe : cost T k a j≤cost T k a i := by
    unfold cost
    rw [form _ _ npos (pos.trans_le le),form _ _ npos pos]
    exact Nat.add_le_add_right (Nat.div_le_div_left le pos) 1
  exact ⟨pos.trans_le le,by omega⟩

private def gasCount (w l c : ℕ) :=
  42*(2*(2^12*(l*w+2)-1 + (w^l+c-1)/c))+(th l-42)*(2*2^12)

private def ratio (k a w l c f : ℕ) := 0<f ∧
  100*(gasCount w l c+42*(3*(k*2^a)-1)+96*((binom (k*2^a) k+f-1)/f)) <
    111*(gasCount w l c+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a)

private theorem ratio_iff (T : Shape) (k a w l s j c f : ℕ)
    (wcount : Fintype.card (layer w l s)=c) (fcount : count T k j=f) :
    accepts T 2 12 k a w l s j ↔ ratio k a w l c f := by
  subst c; subst f; rfl

private theorem signer_eq (T : Shape) (k a w l s m c f : ℕ)
    (wcount : Fintype.card (layer w l s)=c) (fcount : count T k m=f) :
    signer 2 12 k a w l s (cost T k a m) =
      2*(2^12*(l*w+2)-1+(w^l+c-1)/c)+(3*(k*2^a)-1)+2*((binom (k*2^a) k+f-1)/f) := by
  subst c; subst f; rfl

private theorem word16 : Fintype.card (layer 24 28 480) = 267430424425333060053132225839458 :=
  B_c442b0087dece921ddc60b1c71135369fe26187f5745474c3fb4e2b2f1e8ebcb.PorsWords.actual_witness_counts.1

private theorem word20 : Fintype.card (layer 22 29 450) = 734034997610577817650969011613712 :=
  B_c442b0087dece921ddc60b1c71135369fe26187f5745474c3fb4e2b2f1e8ebcb.PorsWords.actual_witness_counts.2

private theorem pick16 :
    choice (tree 9 13) 2 12 9 13 24 28 480 83 := by
  have prev : count (tree 9 13) 9 82 = 303488524140323976175996603736064 := c9_13_82
  refine ⟨by decide,by decide,?_,Or.inl ?_,?_⟩
  · exact lt_of_lt_of_eq (by decide) prev.symm
  · apply (ratio_iff _ _ _ _ _ _ _ _ _ word16 subsets16).mpr
    unfold ratio
    decide +kernel
  · intro j start stop
    change 82≤j at start
    rw [show j=82 by omega]
    intro hit
    have no : ¬ratio 9 13 24 28 267430424425333060053132225839458 303488524140323976175996603736064 := by
      unfold ratio
      decide +kernel
    exact no ((ratio_iff _ _ _ _ _ _ _ _ _ word16 prev).mp hit)

private theorem pick20 :
    choice (tree 8 16) 2 12 8 16 22 29 450 95 := by
  have prev : count (tree 8 16) 8 94 = 205886724379025568941566210703556608 := c8_16_94
  refine ⟨by decide,by decide,start20_positive,Or.inl ?_,?_⟩
  · apply (ratio_iff _ _ _ _ _ _ _ _ _ word20 subsets20).mpr
    unfold ratio
    decide +kernel
  · intro j _ stop hit
    have no : ¬ratio 8 16 22 29 734034997610577817650969011613712 205886724379025568941566210703556608 := by
      unfold ratio
      decide +kernel
    exact no ((ratio_iff _ _ _ _ _ _ _ _ _ word20 prev).mp
      (monotone_accept _ _ _ _ _ _ _ _ j 94 (by omega) hit))

private theorem risk16 : expectation 16 24 9 13 ≤ 1/(2:ℚ)^128 := by
  have hit := _root_.B_dd5722d396c04bdce0f482559fa1f913f6fedd93002ec1c471fe5e00dc135536.PorsProof.q16_pors_security
  unfold expectation PorsMonotone.average PorsMonotone.mass
  rw [sum_div]
  simpa only [one_div_pow,show (2:ℚ)^24=16777216 by norm_num,
    show (2:ℕ)^16=65536 by decide,show 9*2^13=73728 by decide] using hit

private theorem risk20 : expectation 20 24 8 16 ≤ 1/(2:ℚ)^128 := by
  have hit := _root_.B_dd5722d396c04bdce0f482559fa1f913f6fedd93002ec1c471fe5e00dc135536.PorsProof.q20_pors_security
  unfold expectation PorsMonotone.average PorsMonotone.mass
  rw [sum_div]
  simpa only [one_div_pow,show (2:ℚ)^24=16777216 by norm_num,
    show (2:ℕ)^20=1048576 by decide,show 8*2^16=524288 by decide] using hit

private theorem signing16 : porsSigning 2 12 9 13 24 28 480 83 = 9698479 :=
  (signer_eq _ _ _ _ _ _ _ _ _ word16 subsets16).trans (by decide +kernel)

private theorem signing20 : porsSigning 2 12 8 16 22 29 450 95 = 9903881 :=
  (signer_eq _ _ _ _ _ _ _ _ _ word20 subsets20).trans (by decide +kernel)

/-- The concrete PORS+FP byte-floor parameters pass the study predicate at q_s = 2^16. -/
theorem byte_witness_16 : PorsAdmissible 16 2 12 9 13 24 28 480 83 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    lt_of_lt_of_eq (by decide) word16.symm, pick16,
    signing16.le.trans (by decide), by decide, risk16⟩

/-- The concrete PORS+FP byte-floor parameters pass the study predicate at q_s = 2^20. -/
theorem byte_witness_20 : PorsAdmissible 20 2 12 8 16 22 29 450 95 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    lt_of_lt_of_eq (by decide) word20.symm, pick20,
    signing20.le.trans (by decide), by decide, risk20⟩

/-- At the byte minimum for q_s = 2^16, the specified PORS+FP tuple realizes
    these exact counts and the track gas on raw verifier hashes. -/
theorem byte_profile_16 :
    Feasible 16 2792 449 9698479 ∧ trackGas 2792 449 = 167987 ∧
      IsLeast {B : ℕ | ∃ H T, Feasible 16 B H T} 2792 :=
  ⟨by
      have h := pors_feasible byte_witness_16
      rw [signing16] at h
      exact h,
    trackGas_floor_raw.1, byte_minima_16⟩

/-- At the byte minimum for q_s = 2^20, the specified PORS+FP tuple realizes
    these exact counts and the track gas on raw verifier hashes. -/
theorem byte_profile_20 :
    Feasible 20 3000 450 9903881 ∧ trackGas 3000 450 = 171509 ∧
      IsLeast {B : ℕ | ∃ H T, Feasible 20 B H T} 3000 :=
  ⟨by
      have h := pors_feasible byte_witness_20
      rw [signing20] at h
      exact h,
    trackGas_floor_raw.2, byte_minima_20⟩

end FloorStudy.ByteProfiles
