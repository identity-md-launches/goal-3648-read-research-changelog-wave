import FloorStudy.ForsExclusion20.Coverage

namespace FloorStudy.ForsExclusion20

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem checked1 : (List.range' 1 15).all (pairCovered 1) = true := by
  decide +kernel

private theorem checked2 : (List.range' 1 15).all (pairCovered 2) = true := by
  decide +kernel

private theorem checked3 : (List.range' 1 15).all (pairCovered 3) = true := by
  decide +kernel

private theorem checked4 : (List.range' 1 15).all (pairCovered 4) = true := by
  decide +kernel

private theorem checked5 : (List.range' 1 15).all (pairCovered 5) = true := by
  decide +kernel

private theorem checked6 : (List.range' 1 15).all (pairCovered 6) = true := by
  decide +kernel

private theorem checked7 : (List.range' 1 15).all (pairCovered 7) = true := by
  decide +kernel

private theorem checked8 : (List.range' 1 15).all (pairCovered 8) = true := by
  decide +kernel

private theorem checked9 : (List.range' 1 15).all (pairCovered 9) = true := by
  decide +kernel

private theorem checked10 : (List.range' 1 15).all (pairCovered 10) = true := by
  decide +kernel

private theorem checked11 : (List.range' 1 15).all (pairCovered 11) = true := by
  decide +kernel

theorem pairs_covered {d u : ℕ} (hd : 0 < d) (hD : d ≤ 11)
    (hu : 0 < u) (hU : u ≤ 15) : pairCovered d u = true := by
  have hm : u ∈ List.range' 1 15 := List.mem_range'_1.mpr ⟨hu, by omega⟩
  interval_cases d
  · exact List.all_eq_true.mp checked1 u hm
  · exact List.all_eq_true.mp checked2 u hm
  · exact List.all_eq_true.mp checked3 u hm
  · exact List.all_eq_true.mp checked4 u hm
  · exact List.all_eq_true.mp checked5 u hm
  · exact List.all_eq_true.mp checked6 u hm
  · exact List.all_eq_true.mp checked7 u hm
  · exact List.all_eq_true.mp checked8 u hm
  · exact List.all_eq_true.mp checked9 u hm
  · exact List.all_eq_true.mp checked10 u hm
  · exact List.all_eq_true.mp checked11 u hm

end FloorStudy.ForsExclusion20
