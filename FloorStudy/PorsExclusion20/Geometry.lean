import FloorStudy.PorsExclusion20.PairCoverage
import FloorStudy.PorsExclusion20.ShapeDomain

namespace FloorStudy.PorsExclusion20

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- At every risk-only row, a height above its certified endpoint already
fails the gas bound at the minimum admissible length. -/
private theorem riskHeights_checked :
    certificateRiskRows.all (fun r =>
      (List.range' 1 11).all (fun d =>
        (List.range' 1 15).all (fun u =>
          decide (d*u ≤ r.2.2 ∨ 147693 ≤ gasBase d u r.1 r.2.1 19)))) = true := by
  decide +kernel

private theorem risk_height_or_gas {d u k a H : ℕ}
    (hr : (k,a,H) ∈ certificateRiskRows)
    (hd : 1 ≤ d) (hdmax : d ≤ 11)
    (hu : 1 ≤ u) (humax : u ≤ 15) :
    d*u ≤ H ∨ 147693 ≤ gasBase d u k a 19 := by
  have h := List.all_eq_true.mp riskHeights_checked (k,a,H) hr
  have h' := List.all_eq_true.mp h d
    (List.mem_range'_1.mpr ⟨hd, by omega⟩)
  exact of_decide_eq_true (List.all_eq_true.mp h' u
    (List.mem_range'_1.mpr ⟨hu, by omega⟩))

/-- This is the finite geometry reduction used by the remaining length proof.
It covers every original `d,u,k,a`, including single-tree `d=1`. -/
theorem reaches_length_shape {d u k a w l s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hg : PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s)) :
    (k,a,d,u) ∈ lengthShapes := by
  obtain ⟨_, _, hdmax, _, _, _, humax, _, _, _, _, _⟩ :=
    PorsBounds.strict20_envelope ha hg
  have hl := PorsBounds.length_ge_19 ha
  obtain ⟨r, hr, hk, hA, hreason⟩ := reaches_risk_or_split ha hg
  rcases hreason with hRisk | hSplit
  · have hm : (k,a,r.height) ∈ certificateRiskRows := by
      rw [← pairRows_risk]
      exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [hRisk]⟩,
        by simp [hk,hA]⟩
    rcases risk_height_or_gas hm ha.1 hdmax ha.2.1 humax with hh | hb
    · exact False.elim ((certificate_risk_reject hm hh) ha)
    · exact False.elim ((length_reject ha hl hb) hg)
  · have hm : (k,a,r.height) ∈ certificateSplitRows := by
      rw [← pairRows_split]
      exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [hSplit]⟩,
        by simp [hk,hA]⟩
    have hh : r.height ≤ d*u := by
      by_contra hn
      exact (certificate_split_risk_reject hm (by omega)) ha
    have hs : minSigning d u k a ≤ 10000000 := minSigning_le_cap ha
    have hb : gasBase d u k a 19 < 147693 := by
      by_contra hn
      exact (length_reject ha hl (by omega)) hg
    have hpossible : (k,a,d,u) ∈ possibleShapes := by
      unfold possibleShapes
      apply List.mem_flatMap.mpr
      refine ⟨(k,a,r.height), hm, ?_⟩
      apply List.mem_flatMap.mpr
      refine ⟨d, List.mem_range'_1.mpr ⟨ha.1, by omega⟩, ?_⟩
      apply List.mem_filterMap.mpr
      refine ⟨u, List.mem_range'_1.mpr ⟨ha.2.1, by omega⟩, ?_⟩
      simp [hh, hs, hb]
    rw [← possibleShapes_eq_lengthShapes]
    exact hpossible

end FloorStudy.PorsExclusion20
