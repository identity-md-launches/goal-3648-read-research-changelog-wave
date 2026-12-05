import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g27_00 : Group := ⟨(107, 8, 4, 1), [
  (107, 8, 4)
]⟩
theorem g27_00_valid : groupValid g27_00 = true := by decide +kernel

def g27_01 : Group := ⟨(107, 10, 3, 1), [
  (107, 10, 3)
]⟩
theorem g27_01_valid : groupValid g27_01 = true := by decide +kernel

def chunk27 : List Group := [g27_00, g27_01]
theorem chunk27_valid : (chunk27).all groupValid = true := by
  simp only [chunk27, List.all_cons, List.all_nil, g27_00_valid, g27_01_valid, Bool.true_and]

end FloorStudy.RiskLower20
