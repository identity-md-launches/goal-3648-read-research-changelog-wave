import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g20_00 : Group := ⟨(66, 28, 2, 2), [
  (66, 27, 2), (66, 28, 2)
]⟩
theorem g20_00_valid : groupValid g20_00 = true := by decide +kernel

def g20_01 : Group := ⟨(67, 8, 9, 1), [
  (67, 8, 9)
]⟩
theorem g20_01_valid : groupValid g20_01 = true := by decide +kernel

def g20_02 : Group := ⟨(67, 13, 5, 1), [
  (67, 13, 5)
]⟩
theorem g20_02_valid : groupValid g20_02 = true := by decide +kernel

def g20_03 : Group := ⟨(68, 4, 19, 1), [
  (68, 4, 19)
]⟩
theorem g20_03_valid : groupValid g20_03 = true := by decide +kernel

def g20_04 : Group := ⟨(68, 5, 15, 1), [
  (68, 5, 15)
]⟩
theorem g20_04_valid : groupValid g20_04 = true := by decide +kernel

def g20_05 : Group := ⟨(68, 19, 3, 1), [
  (68, 19, 3)
]⟩
theorem g20_05_valid : groupValid g20_05 = true := by decide +kernel

def g20_06 : Group := ⟨(68, 26, 2, 2), [
  (68, 26, 2)
]⟩
theorem g20_06_valid : groupValid g20_06 = true := by decide +kernel

def g20_07 : Group := ⟨(69, 6, 12, 1), [
  (69, 6, 12)
]⟩
theorem g20_07_valid : groupValid g20_07 = true := by decide +kernel

def g20_08 : Group := ⟨(69, 11, 6, 1), [
  (69, 11, 6)
]⟩
theorem g20_08_valid : groupValid g20_08 = true := by decide +kernel

def g20_09 : Group := ⟨(70, 7, 10, 1), [
  (70, 7, 10)
]⟩
theorem g20_09_valid : groupValid g20_09 = true := by decide +kernel

def g20_10 : Group := ⟨(70, 15, 4, 1), [
  (70, 15, 4)
]⟩
theorem g20_10_valid : groupValid g20_10 = true := by decide +kernel

def g20_11 : Group := ⟨(70, 25, 2, 1), [
  (70, 25, 2)
]⟩
theorem g20_11_valid : groupValid g20_11 = true := by decide +kernel

def chunk20 : List Group := [g20_00, g20_01, g20_02, g20_03, g20_04, g20_05, g20_06, g20_07, g20_08, g20_09, g20_10, g20_11]
theorem chunk20_valid : (chunk20).all groupValid = true := by
  simp only [chunk20, List.all_cons, List.all_nil, g20_00_valid, g20_01_valid, g20_02_valid, g20_03_valid, g20_04_valid, g20_05_valid, g20_06_valid, g20_07_valid, g20_08_valid, g20_09_valid, g20_10_valid, g20_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
