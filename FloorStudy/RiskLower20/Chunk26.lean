import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g26_00 : Group := ⟨(99, 8, 5, 1), [
  (99, 8, 5)
]⟩
theorem g26_00_valid : groupValid g26_00 = true := by decide +kernel

def g26_01 : Group := ⟨(99, 16, 2, 1), [
  (99, 16, 2)
]⟩
theorem g26_01_valid : groupValid g26_01 = true := by decide +kernel

def g26_02 : Group := ⟨(99, 26, 1, 1), [
  (99, 26, 1)
]⟩
theorem g26_02_valid : groupValid g26_02 = true := by decide +kernel

def g26_03 : Group := ⟨(100, 4, 11, 1), [
  (100, 4, 11)
]⟩
theorem g26_03_valid : groupValid g26_03 = true := by decide +kernel

def g26_04 : Group := ⟨(100, 6, 7, 1), [
  (100, 6, 7)
]⟩
theorem g26_04_valid : groupValid g26_04 = true := by decide +kernel

def g26_05 : Group := ⟨(102, 9, 4, 1), [
  (102, 9, 4)
]⟩
theorem g26_05_valid : groupValid g26_05 = true := by decide +kernel

def g26_06 : Group := ⟨(102, 15, 2, 1), [
  (102, 15, 2)
]⟩
theorem g26_06_valid : groupValid g26_06 = true := by decide +kernel

def g26_07 : Group := ⟨(103, 5, 8, 1), [
  (103, 5, 8)
]⟩
theorem g26_07_valid : groupValid g26_07 = true := by decide +kernel

def g26_08 : Group := ⟨(103, 11, 3, 1), [
  (103, 11, 3)
]⟩
theorem g26_08_valid : groupValid g26_08 = true := by decide +kernel

def g26_09 : Group := ⟨(105, 7, 5, 1), [
  (105, 7, 5)
]⟩
theorem g26_09_valid : groupValid g26_09 = true := by decide +kernel

def g26_10 : Group := ⟨(105, 14, 2, 1), [
  (105, 14, 2)
]⟩
theorem g26_10_valid : groupValid g26_10 = true := by decide +kernel

def g26_11 : Group := ⟨(106, 6, 6, 1), [
  (106, 6, 6)
]⟩
theorem g26_11_valid : groupValid g26_11 = true := by decide +kernel

def chunk26 : List Group := [g26_00, g26_01, g26_02, g26_03, g26_04, g26_05, g26_06, g26_07, g26_08, g26_09, g26_10, g26_11]
theorem chunk26_valid : (chunk26).all groupValid = true := by
  simp only [chunk26, List.all_cons, List.all_nil, g26_00_valid, g26_01_valid, g26_02_valid, g26_03_valid, g26_04_valid, g26_05_valid, g26_06_valid, g26_07_valid, g26_08_valid, g26_09_valid, g26_10_valid, g26_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
