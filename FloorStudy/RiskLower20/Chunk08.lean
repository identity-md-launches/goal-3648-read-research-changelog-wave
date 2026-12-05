import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g08_00 : Group := ⟨(26, 16, 8, 3), [
  (26, 16, 8)
]⟩
theorem g08_00_valid : groupValid g08_00 = true := by decide +kernel

def g08_01 : Group := ⟨(26, 19, 7, 4), [
  (26, 19, 7)
]⟩
theorem g08_01_valid : groupValid g08_01 = true := by decide +kernel

def g08_02 : Group := ⟨(26, 24, 6, 5), [
  (26, 24, 6)
]⟩
theorem g08_02_valid : groupValid g08_02 = true := by decide +kernel

def g08_03 : Group := ⟨(26, 33, 5, 6), [
  (26, 32, 5), (26, 33, 5)
]⟩
theorem g08_03_valid : groupValid g08_03 = true := by decide +kernel

def g08_04 : Group := ⟨(27, 9, 13, 2), [
  (27, 9, 13)
]⟩
theorem g08_04_valid : groupValid g08_04 = true := by decide +kernel

def g08_05 : Group := ⟨(27, 12, 10, 2), [
  (27, 12, 10)
]⟩
theorem g08_05_valid : groupValid g08_05 = true := by decide +kernel

def g08_06 : Group := ⟨(27, 23, 6, 5), [
  (27, 23, 6)
]⟩
theorem g08_06_valid : groupValid g08_06 = true := by decide +kernel

def g08_07 : Group := ⟨(27, 31, 5, 6), [
  (27, 30, 5), (27, 31, 5)
]⟩
theorem g08_07_valid : groupValid g08_07 = true := by decide +kernel

def g08_08 : Group := ⟨(27, 49, 4, 6), [
  (2, 49, 4), (7, 48, 4), (12, 47, 4), (15, 45, 4), (15, 46, 4), (20, 44, 4),
  (24, 43, 4)
]⟩
theorem g08_08_valid : groupValid g08_08 = true := by decide +kernel

def g08_09 : Group := ⟨(28, 6, 19, 2), [
  (28, 6, 19)
]⟩
theorem g08_09_valid : groupValid g08_09 = true := by decide +kernel

def g08_10 : Group := ⟨(28, 15, 8, 3), [
  (28, 15, 8)
]⟩
theorem g08_10_valid : groupValid g08_10 = true := by decide +kernel

def g08_11 : Group := ⟨(28, 18, 7, 5), [
  (28, 18, 7)
]⟩
theorem g08_11_valid : groupValid g08_11 = true := by decide +kernel

def chunk08 : List Group := [g08_00, g08_01, g08_02, g08_03, g08_04, g08_05, g08_06, g08_07, g08_08, g08_09, g08_10, g08_11]
theorem chunk08_valid : (chunk08).all groupValid = true := by
  simp only [chunk08, List.all_cons, List.all_nil, g08_00_valid, g08_01_valid, g08_02_valid, g08_03_valid, g08_04_valid, g08_05_valid, g08_06_valid, g08_07_valid, g08_08_valid, g08_09_valid, g08_10_valid, g08_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
