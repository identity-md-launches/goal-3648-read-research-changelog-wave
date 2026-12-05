import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g16_00 : Group := ⟨(49, 29, 3, 2), [
  (49, 29, 3)
]⟩
theorem g16_00_valid : groupValid g16_00 = true := by decide +kernel

def g16_01 : Group := ⟨(50, 28, 3, 2), [
  (50, 28, 3)
]⟩
theorem g16_01_valid : groupValid g16_01 = true := by decide +kernel

def g16_02 : Group := ⟨(50, 81, 2, 4), [
  (2, 81, 2), (5, 80, 2), (8, 79, 2), (11, 78, 2), (14, 77, 2), (15, 75, 2),
  (15, 76, 2), (16, 74, 2), (18, 73, 2), (22, 72, 2), (24, 71, 2), (28, 70, 2),
  (30, 67, 2), (30, 68, 2), (30, 69, 2), (33, 66, 2), (36, 65, 2), (39, 64, 2),
  (42, 63, 2), (45, 59, 2), (45, 60, 2), (45, 61, 2), (45, 62, 2), (48, 58, 2)
]⟩
theorem g16_02_valid : groupValid g16_02 = true := by decide +kernel

def g16_03 : Group := ⟨(51, 6, 15, 1), [
  (51, 6, 15)
]⟩
theorem g16_03_valid : groupValid g16_03 = true := by decide +kernel

def g16_04 : Group := ⟨(51, 8, 11, 1), [
  (51, 8, 11)
]⟩
theorem g16_04_valid : groupValid g16_04 = true := by decide +kernel

def g16_05 : Group := ⟨(51, 19, 4, 2), [
  (51, 19, 4)
]⟩
theorem g16_05_valid : groupValid g16_05 = true := by decide +kernel

def g16_06 : Group := ⟨(51, 27, 3, 2), [
  (51, 27, 3)
]⟩
theorem g16_06_valid : groupValid g16_06 = true := by decide +kernel

def g16_07 : Group := ⟨(52, 60, 2, 3), [
  (52, 55, 2), (52, 56, 2), (52, 57, 2)
]⟩
theorem g16_07_valid : groupValid g16_07 = true := by decide +kernel

def g16_08 : Group := ⟨(53, 5, 18, 1), [
  (53, 5, 18)
]⟩
theorem g16_08_valid : groupValid g16_08 = true := by decide +kernel

def g16_09 : Group := ⟨(53, 26, 3, 2), [
  (53, 26, 3)
]⟩
theorem g16_09_valid : groupValid g16_09 = true := by decide +kernel

def g16_10 : Group := ⟨(53, 54, 2, 3), [
  (53, 50, 2), (53, 51, 2), (53, 52, 2), (53, 53, 2), (53, 54, 2)
]⟩
theorem g16_10_valid : groupValid g16_10 = true := by decide +kernel

def g16_11 : Group := ⟨(54, 13, 6, 1), [
  (54, 13, 6)
]⟩
theorem g16_11_valid : groupValid g16_11 = true := by decide +kernel

def chunk16 : List Group := [g16_00, g16_01, g16_02, g16_03, g16_04, g16_05, g16_06, g16_07, g16_08, g16_09, g16_10, g16_11]
theorem chunk16_valid : (chunk16).all groupValid = true := by
  simp only [chunk16, List.all_cons, List.all_nil, g16_00_valid, g16_01_valid, g16_02_valid, g16_03_valid, g16_04_valid, g16_05_valid, g16_06_valid, g16_07_valid, g16_08_valid, g16_09_valid, g16_10_valid, g16_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
