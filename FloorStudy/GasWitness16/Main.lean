import FloorStudy.Model
import FloorStudy.WordCounts.Main
import FloorStudy.OctopusCounts.Traces
import FloorStudy.WitnessRisk.Main

/-! Kernel attainment for the study predicate, not a full security reduction.
The numerical trace agrees with certificates/attainment/witnesses.json. -/
namespace FloorStudy.GasWitness16
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsCdf
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.TermPors
open _root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel

set_option maxHeartbeats 200000
set_option maxRecDepth 10000

theorem word_count : Fintype.card (layer 5 56 160) =
    1295964608183054071268961816955863 :=
  (WordCounts.card_eq_count 5 56 160).trans WordCounts.eval_5_56_160.1

theorem word_attempts : attempts 5 56 160 = 1070847 :=
  (WordCounts.pors_attempts_eq 5 56 160).trans WordCounts.eval_5_56_160.2.2

theorem octopus_attempts : cost (tree 9 17) 9 17 118 = 375097 :=
  OctopusCounts.trace16.2.2.2.2.2.2.2.2.2.2.2.2.2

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

/-- Every one of the four earlier chooser candidates is supported and rejected. -/
theorem supported_rejections : ∀ j : ℕ, 114 ≤ j → j < 118 →
    0 < count (tree 9 17) 9 j ∧ ¬ accepts (tree 9 17) 1 14 9 17 5 56 160 j := by
  obtain ⟨_,_,_,live,c114,_,c115,_,c116,_,c117,_,_,_⟩ := OctopusCounts.trace16
  intro j lo hi
  have support := OctopusCounts.support_mono lo live
  refine ⟨support, ?_⟩
  interval_cases j
  · intro hit
    exact (by unfold ratio; decide +kernel : ¬ ratio 1 14 9 17 5 56 1295964608183054071268961816955863 3364940236800263238778741881208277261484032)
      ((ratio_iff _ _ _ _ _ _ _ _ _ _ word_count c114).mp hit)
  · intro hit
    exact (by unfold ratio; decide +kernel : ¬ ratio 1 14 9 17 5 56 1295964608183054071268961816955863 5980220306918571649620626083202896211607552)
      ((ratio_iff _ _ _ _ _ _ _ _ _ _ word_count c115).mp hit)
  · intro hit
    exact (by unfold ratio; decide +kernel : ¬ ratio 1 14 9 17 5 56 1295964608183054071268961816955863 10571743184358187242267869328920067094740992)
      ((ratio_iff _ _ _ _ _ _ _ _ _ _ word_count c116).mp hit)
  · intro hit
    exact (by unfold ratio; decide +kernel : ¬ ratio 1 14 9 17 5 56 1295964608183054071268961816955863 18586824254667499201553732564678306603073536)
      ((ratio_iff _ _ _ _ _ _ _ _ _ _ word_count c117).mp hit)

/-- First acceptance is 118, rather than the twentieth-cutoff fallback. -/
theorem chooser : choice (tree 9 17) 1 14 9 17 5 56 160 118 := by
  refine ⟨by decide, by decide, OctopusCounts.trace16.2.2.2.1, Or.inl ?_, ?_⟩
  · apply (ratio_iff _ _ _ _ _ _ _ _ _ _ word_count
      OctopusCounts.trace16.2.2.2.2.2.2.2.2.2.2.2.2.1).mpr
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

theorem signing : porsSigning 1 14 9 17 5 56 160 118 = 9980271 :=
  (signer_bridge _ _ _ _ _ _ _ _ _ _ word_count OctopusCounts.trace16.2.2.2.2.2.2.2.2.2.2.2.2.1).trans
    (by decide +kernel)

/-- Concrete admissibility under the unchanged full-word benchmark model. -/
theorem gas_witness_16 : PorsAdmissible 16 1 14 9 17 5 56 160 118 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    lt_of_lt_of_eq (by decide) word_count.symm, chooser,
    signing.le.trans (by decide), by decide, WitnessRisk.risk16⟩

theorem gas_profile_16 :
    Feasible 16 3188 208 9980271 ∧ trackGas 3188 208 = 127520 := by
  constructor
  · have h := pors_feasible gas_witness_16
    rw [signing] at h
    exact h
  · decide +kernel

end FloorStudy.GasWitness16
