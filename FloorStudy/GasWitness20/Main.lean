import FloorStudy.Model
import FloorStudy.WordCounts.Main
import FloorStudy.OctopusCounts.Traces
import FloorStudy.WitnessRisk.Main

/-! Kernel attainment at q_s = 2^20 for the study's security predicate.
The numerical trace is cross-checked against certificates/attainment/witnesses.json.
This establishes the modeled predicate, not a full security reduction. -/
namespace FloorStudy.GasWitness20
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsCdf
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.TermPors
open _root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel

set_option maxHeartbeats 200000
set_option maxRecDepth 10000

theorem word_count : Fintype.card (layer 6 50 180) =
    583311340952280327232898573684065 :=
  (WordCounts.card_eq_count 6 50 180).trans WordCounts.eval_6_50_180.1

theorem word_attempts : attempts 6 50 180 = 1385678 :=
  (WordCounts.pors_attempts_eq 6 50 180).trans WordCounts.eval_6_50_180.2.2

theorem octopus_attempts : cost (tree 9 14) 9 14 92 = 277832 :=
  OctopusCounts.trace20.2.2.2.2.2.2.2.2.2

private def gasCount (d u w l c : ℕ) :=
  42*(d*(2^u*(l*w+2)-1+(w^l+c-1)/c))+(th l-42)*(d*2^u)

private def ratio (d u k a w l c f : ℕ) := 0 < f ∧
  100*(gasCount d u w l c+42*(3*(k*2^a)-1)+96*((binom (k*2^a) k+f-1)/f)) <
    111*(gasCount d u w l c+42*(k-1)*(3*2^a-1)+th (k-1)+96*2^a)

private theorem ratio_iff (d u k a w l s j c f : ℕ)
    (hc : Fintype.card (layer w l s) = c)
    (hf : count (tree k a) k j = f) :
    accepts (tree k a) d u k a w l s j ↔ ratio d u k a w l c f := by
  subst c
  subst f
  rfl

/-- Both earlier chooser candidates are supported and rejected. -/
theorem supported_rejections : ∀ j : ℕ, 90 ≤ j → j < 92 →
    0 < count (tree 9 14) 9 j ∧ ¬ accepts (tree 9 14) 2 13 9 14 6 50 180 j := by
  obtain ⟨_,_,_,live,c90,_,c91,_,_,_⟩ := OctopusCounts.trace20
  intro j lo hi
  have support := OctopusCounts.support_mono lo live
  refine ⟨support, ?_⟩
  interval_cases j
  · intro hit
    exact (by unfold ratio; decide +kernel : ¬ ratio 2 13 9 14 6 50 583311340952280327232898573684065 102131648953693871165841193784328192)
      ((ratio_iff _ _ _ _ _ _ _ _ _ _ word_count c90).mp hit)
  · intro hit
    exact (by unfold ratio; decide +kernel : ¬ ratio 2 13 9 14 6 50 583311340952280327232898573684065 183337577899101592991831407256944640)
      ((ratio_iff _ _ _ _ _ _ _ _ _ _ word_count c91).mp hit)

/-- The first accepted cutoff is 92, after two supported rejections. -/
theorem chooser : choice (tree 9 14) 2 13 9 14 6 50 180 92 := by
  refine ⟨by decide, by decide, OctopusCounts.trace20.2.2.2.1, Or.inl ?_, ?_⟩
  · apply (ratio_iff _ _ _ _ _ _ _ _ _ _ word_count
      OctopusCounts.trace20.2.2.2.2.2.2.2.2.1).mpr
    unfold ratio
    decide +kernel
  · intro j lo hi
    exact (supported_rejections j lo hi).2

private theorem signer_bridge (d u k a w l s m c f : ℕ)
    (hc : Fintype.card (layer w l s) = c)
    (hf : count (tree k a) k m = f) :
    porsSigning d u k a w l s m =
      d*(2^u*(l*w+2)-1+(w^l+c-1)/c)+(3*(k*2^a)-1)+
        2*((binom (k*2^a) k+f-1)/f) := by
  subst c
  subst f
  rfl

theorem signing : porsSigning 2 13 9 14 6 50 180 92 = 8717353 :=
  (signer_bridge _ _ _ _ _ _ _ _ _ _ word_count OctopusCounts.trace20.2.2.2.2.2.2.2.2.1).trans
    (by decide +kernel)

/-- Concrete PORS+FP admissibility under the unchanged full-word model. -/
theorem gas_witness_20 : PorsAdmissible 20 2 13 9 14 6 50 180 92 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    lt_of_lt_of_eq (by decide) word_count.symm, chooser,
    signing.le.trans (by decide), by decide, WitnessRisk.risk20⟩

theorem gas_profile_20 :
    Feasible 20 3672 272 8717353 ∧ trackGas 3672 272 = 147693 := by
  constructor
  · have h := pors_feasible gas_witness_20
    rw [signing] at h
    exact h
  · decide +kernel

end FloorStudy.GasWitness20
