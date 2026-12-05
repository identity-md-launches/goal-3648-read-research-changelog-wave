import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g10_00 : Group := ⟨(31, 10, 11, 2), [
  (31, 10, 11)
]⟩
theorem g10_00_valid : groupValid g10_00 = true := by decide +kernel

def g10_01 : Group := ⟨(31, 11, 10, 2), [
  (31, 11, 10)
]⟩
theorem g10_01_valid : groupValid g10_01 = true := by decide +kernel

def g10_02 : Group := ⟨(31, 14, 8, 2), [
  (31, 14, 8)
]⟩
theorem g10_02_valid : groupValid g10_02 = true := by decide +kernel

def g10_03 : Group := ⟨(31, 25, 5, 3), [
  (31, 25, 5)
]⟩
theorem g10_03_valid : groupValid g10_03 = true := by decide +kernel

def g10_04 : Group := ⟨(31, 37, 4, 4), [
  (31, 36, 4), (31, 37, 4)
]⟩
theorem g10_04_valid : groupValid g10_04 = true := by decide +kernel

def g10_05 : Group := ⟨(32, 9, 12, 2), [
  (32, 9, 12)
]⟩
theorem g10_05_valid : groupValid g10_05 = true := by decide +kernel

def g10_06 : Group := ⟨(32, 16, 7, 2), [
  (32, 16, 7)
]⟩
theorem g10_06_valid : groupValid g10_06 = true := by decide +kernel

def g10_07 : Group := ⟨(32, 19, 6, 2), [
  (32, 19, 6)
]⟩
theorem g10_07_valid : groupValid g10_07 = true := by decide +kernel

def g10_08 : Group := ⟨(32, 24, 5, 3), [
  (32, 24, 5)
]⟩
theorem g10_08_valid : groupValid g10_08 = true := by decide +kernel

def g10_09 : Group := ⟨(32, 35, 4, 4), [
  (32, 34, 4), (32, 35, 4)
]⟩
theorem g10_09_valid : groupValid g10_09 = true := by decide +kernel

def g10_10 : Group := ⟨(33, 12, 9, 2), [
  (33, 12, 9)
]⟩
theorem g10_10_valid : groupValid g10_10 = true := by decide +kernel

def g10_11 : Group := ⟨(33, 23, 5, 3), [
  (33, 23, 5)
]⟩
theorem g10_11_valid : groupValid g10_11 = true := by decide +kernel

def chunk10 : List Group := [g10_00, g10_01, g10_02, g10_03, g10_04, g10_05, g10_06, g10_07, g10_08, g10_09, g10_10, g10_11]
theorem chunk10_valid : (chunk10).all groupValid = true := by
  simp only [chunk10, List.all_cons, List.all_nil, g10_00_valid, g10_01_valid, g10_02_valid, g10_03_valid, g10_04_valid, g10_05_valid, g10_06_valid, g10_07_valid, g10_08_valid, g10_09_valid, g10_10_valid, g10_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
