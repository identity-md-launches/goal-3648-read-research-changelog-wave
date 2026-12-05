import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g21_00 : Group := ⟨(72, 4, 18, 1), [
  (72, 4, 18)
]⟩
theorem g21_00_valid : groupValid g21_00 = true := by decide +kernel

def g21_01 : Group := ⟨(73, 5, 14, 1), [
  (73, 5, 14)
]⟩
theorem g21_01_valid : groupValid g21_01 = true := by decide +kernel

def g21_02 : Group := ⟨(73, 18, 3, 1), [
  (73, 18, 3)
]⟩
theorem g21_02_valid : groupValid g21_02 = true := by decide +kernel

def g21_03 : Group := ⟨(73, 24, 2, 1), [
  (73, 24, 2)
]⟩
theorem g21_03_valid : groupValid g21_03 = true := by decide +kernel

def g21_04 : Group := ⟨(74, 9, 7, 1), [
  (74, 9, 7)
]⟩
theorem g21_04_valid : groupValid g21_04 = true := by decide +kernel

def g21_05 : Group := ⟨(74, 12, 5, 1), [
  (74, 12, 5)
]⟩
theorem g21_05_valid : groupValid g21_05 = true := by decide +kernel

def g21_06 : Group := ⟨(75, 6, 11, 1), [
  (75, 6, 11)
]⟩
theorem g21_06_valid : groupValid g21_06 = true := by decide +kernel

def g21_07 : Group := ⟨(75, 8, 8, 1), [
  (75, 8, 8)
]⟩
theorem g21_07_valid : groupValid g21_07 = true := by decide +kernel

def g21_08 : Group := ⟨(75, 14, 4, 1), [
  (75, 14, 4)
]⟩
theorem g21_08_valid : groupValid g21_08 = true := by decide +kernel

def g21_09 : Group := ⟨(76, 4, 17, 1), [
  (76, 4, 17)
]⟩
theorem g21_09_valid : groupValid g21_09 = true := by decide +kernel

def g21_10 : Group := ⟨(76, 10, 6, 1), [
  (76, 10, 6)
]⟩
theorem g21_10_valid : groupValid g21_10 = true := by decide +kernel

def g21_11 : Group := ⟨(76, 23, 2, 1), [
  (76, 23, 2)
]⟩
theorem g21_11_valid : groupValid g21_11 = true := by decide +kernel

def chunk21 : List Group := [g21_00, g21_01, g21_02, g21_03, g21_04, g21_05, g21_06, g21_07, g21_08, g21_09, g21_10, g21_11]
theorem chunk21_valid : (chunk21).all groupValid = true := by
  simp only [chunk21, List.all_cons, List.all_nil, g21_00_valid, g21_01_valid, g21_02_valid, g21_03_valid, g21_04_valid, g21_05_valid, g21_06_valid, g21_07_valid, g21_08_valid, g21_09_valid, g21_10_valid, g21_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
