import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g06_00 : Group := ⟨(22, 32, 6, 11), [
  (22, 30, 6), (22, 31, 6)
]⟩
theorem g06_00_valid : groupValid g06_00 = true := by decide +kernel

def g06_01 : Group := ⟨(23, 7, 18, 3), [
  (23, 7, 18)
]⟩
theorem g06_01_valid : groupValid g06_01 = true := by decide +kernel

def g06_02 : Group := ⟨(23, 10, 13, 4), [
  (23, 10, 13)
]⟩
theorem g06_02_valid : groupValid g06_02 = true := by decide +kernel

def g06_03 : Group := ⟨(23, 11, 12, 4), [
  (23, 11, 12)
]⟩
theorem g06_03_valid : groupValid g06_03 = true := by decide +kernel

def g06_04 : Group := ⟨(23, 12, 11, 3), [
  (23, 12, 11)
]⟩
theorem g06_04_valid : groupValid g06_04 = true := by decide +kernel

def g06_05 : Group := ⟨(23, 18, 8, 4), [
  (23, 18, 8)
]⟩
theorem g06_05_valid : groupValid g06_05 = true := by decide +kernel

def g06_06 : Group := ⟨(23, 22, 7, 5), [
  (23, 22, 7)
]⟩
theorem g06_06_valid : groupValid g06_06 = true := by decide +kernel

def g06_07 : Group := ⟨(23, 29, 6, 8), [
  (23, 28, 6), (23, 29, 6)
]⟩
theorem g06_07_valid : groupValid g06_07 = true := by decide +kernel

def g06_08 : Group := ⟨(23, 41, 5, 7), [
  (2, 41, 5), (8, 40, 5), (14, 39, 5), (15, 38, 5), (18, 37, 5)
]⟩
theorem g06_08_valid : groupValid g06_08 = true := by decide +kernel

def g06_09 : Group := ⟨(24, 9, 14, 3), [
  (24, 9, 14)
]⟩
theorem g06_09_valid : groupValid g06_09 = true := by decide +kernel

def g06_10 : Group := ⟨(24, 13, 10, 3), [
  (24, 13, 10)
]⟩
theorem g06_10_valid : groupValid g06_10 = true := by decide +kernel

def g06_11 : Group := ⟨(24, 15, 9, 4), [
  (24, 15, 9)
]⟩
theorem g06_11_valid : groupValid g06_11 = true := by decide +kernel

def chunk06 : List Group := [g06_00, g06_01, g06_02, g06_03, g06_04, g06_05, g06_06, g06_07, g06_08, g06_09, g06_10, g06_11]
theorem chunk06_valid : (chunk06).all groupValid = true := by
  simp only [chunk06, List.all_cons, List.all_nil, g06_00_valid, g06_01_valid, g06_02_valid, g06_03_valid, g06_04_valid, g06_05_valid, g06_06_valid, g06_07_valid, g06_08_valid, g06_09_valid, g06_10_valid, g06_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
