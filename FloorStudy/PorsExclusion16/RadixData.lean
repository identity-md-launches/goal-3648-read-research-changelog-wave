import FloorStudy.PorsExclusion16.RadixSchema

namespace FloorStudy.PorsExclusion16

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The 17 q16 explicit radix intervals in certificate order. -/
def radixRows : List RadixRow := [
  ⟨9, 17, 1, 14, 41, 9, 88, 93⟩,
  ⟨9, 17, 1, 14, 43, 8, 79, 90⟩,
  ⟨9, 17, 1, 14, 44, 8, 82, 89⟩,
  ⟨9, 17, 1, 14, 45, 8, 85, 87⟩,
  ⟨9, 17, 1, 14, 46, 7, 72, 86⟩,
  ⟨9, 17, 1, 14, 47, 7, 74, 85⟩,
  ⟨9, 17, 1, 14, 48, 7, 76, 83⟩,
  ⟨9, 17, 1, 14, 49, 7, 79, 82⟩,
  ⟨9, 17, 1, 14, 50, 6, 65, 81⟩,
  ⟨9, 17, 1, 14, 51, 6, 66, 79⟩,
  ⟨9, 17, 1, 14, 52, 6, 68, 78⟩,
  ⟨9, 17, 1, 14, 53, 6, 70, 77⟩,
  ⟨9, 17, 1, 14, 54, 6, 72, 75⟩,
  ⟨9, 17, 1, 14, 56, 5, 58, 73⟩,
  ⟨9, 17, 1, 14, 57, 5, 59, 71⟩,
  ⟨9, 17, 1, 14, 58, 5, 60, 70⟩,
  ⟨9, 17, 1, 14, 59, 5, 62, 69⟩
]

theorem radixRows_checked : radixRows.all (fun r => decide r.Valid) = true := by
  decide +kernel

/-- Every length row marked explicit corresponds to exactly one radix row. -/
theorem radixRows_match :
    ((lengthRows.filter (fun r => r.kind == 1)).map
      (fun r => (r.key,r.maxDeficit))) =
    (radixRows.map (fun r => (r.key,r.maxDeficit))) := by
  decide +kernel

end FloorStudy.PorsExclusion16
