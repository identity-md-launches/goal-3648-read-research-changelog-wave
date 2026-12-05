import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g18_00 : Group := ⟨(57, 42, 2, 2), [
  (57, 42, 2)
]⟩
theorem g18_00_valid : groupValid g18_00 = true := by decide +kernel

def g18_01 : Group := ⟨(58, 5, 17, 1), [
  (58, 5, 17)
]⟩
theorem g18_01_valid : groupValid g18_01 = true := by decide +kernel

def g18_02 : Group := ⟨(58, 11, 7, 1), [
  (58, 11, 7)
]⟩
theorem g18_02_valid : groupValid g18_02 = true := by decide +kernel

def g18_03 : Group := ⟨(58, 22, 3, 2), [
  (58, 22, 3)
]⟩
theorem g18_03_valid : groupValid g18_03 = true := by decide +kernel

def g18_04 : Group := ⟨(58, 41, 2, 2), [
  (58, 40, 2), (58, 41, 2)
]⟩
theorem g18_04_valid : groupValid g18_04 = true := by decide +kernel

def g18_05 : Group := ⟨(59, 8, 10, 1), [
  (59, 8, 10)
]⟩
theorem g18_05_valid : groupValid g18_05 = true := by decide +kernel

def g18_06 : Group := ⟨(59, 17, 4, 1), [
  (59, 17, 4)
]⟩
theorem g18_06_valid : groupValid g18_06 = true := by decide +kernel

def g18_07 : Group := ⟨(59, 39, 2, 2), [
  (59, 38, 2), (59, 39, 2)
]⟩
theorem g18_07_valid : groupValid g18_07 = true := by decide +kernel

def g18_08 : Group := ⟨(60, 21, 3, 1), [
  (60, 21, 3)
]⟩
theorem g18_08_valid : groupValid g18_08 = true := by decide +kernel

def g18_09 : Group := ⟨(60, 37, 2, 2), [
  (60, 37, 2)
]⟩
theorem g18_09_valid : groupValid g18_09 = true := by decide +kernel

def g18_10 : Group := ⟨(61, 12, 6, 1), [
  (61, 12, 6)
]⟩
theorem g18_10_valid : groupValid g18_10 = true := by decide +kernel

def g18_11 : Group := ⟨(61, 14, 5, 1), [
  (61, 14, 5)
]⟩
theorem g18_11_valid : groupValid g18_11 = true := by decide +kernel

def chunk18 : List Group := [g18_00, g18_01, g18_02, g18_03, g18_04, g18_05, g18_06, g18_07, g18_08, g18_09, g18_10, g18_11]
theorem chunk18_valid : (chunk18).all groupValid = true := by
  simp only [chunk18, List.all_cons, List.all_nil, g18_00_valid, g18_01_valid, g18_02_valid, g18_03_valid, g18_04_valid, g18_05_valid, g18_06_valid, g18_07_valid, g18_08_valid, g18_09_valid, g18_10_valid, g18_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
