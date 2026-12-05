import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g15_00 : Group := ⟨(46, 32, 3, 2), [
  (46, 32, 3)
]⟩
theorem g15_00_valid : groupValid g15_00 = true := by decide +kernel

def g15_01 : Group := ⟨(47, 9, 10, 1), [
  (47, 9, 10)
]⟩
theorem g15_01_valid : groupValid g15_01 = true := by decide +kernel

def g15_02 : Group := ⟨(47, 11, 8, 1), [
  (47, 11, 8)
]⟩
theorem g15_02_valid : groupValid g15_02 = true := by decide +kernel

def g15_03 : Group := ⟨(47, 14, 6, 1), [
  (47, 14, 6)
]⟩
theorem g15_03_valid : groupValid g15_03 = true := by decide +kernel

def g15_04 : Group := ⟨(47, 31, 3, 2), [
  (47, 31, 3)
]⟩
theorem g15_04_valid : groupValid g15_04 = true := by decide +kernel

def g15_05 : Group := ⟨(48, 5, 19, 1), [
  (48, 5, 19)
]⟩
theorem g15_05_valid : groupValid g15_05 = true := by decide +kernel

def g15_06 : Group := ⟨(48, 21, 4, 2), [
  (48, 21, 4)
]⟩
theorem g15_06_valid : groupValid g15_06 = true := by decide +kernel

def g15_07 : Group := ⟨(48, 30, 3, 2), [
  (48, 30, 3)
]⟩
theorem g15_07_valid : groupValid g15_07 = true := by decide +kernel

def g15_08 : Group := ⟨(49, 7, 13, 1), [
  (49, 7, 13)
]⟩
theorem g15_08_valid : groupValid g15_08 = true := by decide +kernel

def g15_09 : Group := ⟨(49, 12, 7, 1), [
  (49, 12, 7)
]⟩
theorem g15_09_valid : groupValid g15_09 = true := by decide +kernel

def g15_10 : Group := ⟨(49, 16, 5, 2), [
  (49, 16, 5)
]⟩
theorem g15_10_valid : groupValid g15_10 = true := by decide +kernel

def g15_11 : Group := ⟨(49, 20, 4, 2), [
  (49, 20, 4)
]⟩
theorem g15_11_valid : groupValid g15_11 = true := by decide +kernel

def chunk15 : List Group := [g15_00, g15_01, g15_02, g15_03, g15_04, g15_05, g15_06, g15_07, g15_08, g15_09, g15_10, g15_11]
theorem chunk15_valid : (chunk15).all groupValid = true := by
  simp only [chunk15, List.all_cons, List.all_nil, g15_00_valid, g15_01_valid, g15_02_valid, g15_03_valid, g15_04_valid, g15_05_valid, g15_06_valid, g15_07_valid, g15_08_valid, g15_09_valid, g15_10_valid, g15_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
