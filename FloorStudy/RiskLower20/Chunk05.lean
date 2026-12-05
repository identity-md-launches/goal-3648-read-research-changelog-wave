import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g05_00 : Group := ⟨(21, 9, 15, 4), [
  (21, 9, 15)
]⟩
theorem g05_00_valid : groupValid g05_00 = true := by decide +kernel

def g05_01 : Group := ⟨(21, 13, 11, 5), [
  (21, 13, 11)
]⟩
theorem g05_01_valid : groupValid g05_01 = true := by decide +kernel

def g05_02 : Group := ⟨(21, 15, 10, 7), [
  (21, 15, 10)
]⟩
theorem g05_02_valid : groupValid g05_02 = true := by decide +kernel

def g05_03 : Group := ⟨(21, 17, 9, 6), [
  (21, 17, 9)
]⟩
theorem g05_03_valid : groupValid g05_03 = true := by decide +kernel

def g05_04 : Group := ⟨(21, 20, 8, 6), [
  (21, 20, 8)
]⟩
theorem g05_04_valid : groupValid g05_04 = true := by decide +kernel

def g05_05 : Group := ⟨(21, 26, 7, 11), [
  (21, 25, 7), (21, 26, 7)
]⟩
theorem g05_05_valid : groupValid g05_05 = true := by decide +kernel

def g05_06 : Group := ⟨(21, 35, 6, 10), [
  (4, 35, 6), (11, 34, 6), (15, 33, 6), (18, 32, 6)
]⟩
theorem g05_06_valid : groupValid g05_06 = true := by decide +kernel

def g05_07 : Group := ⟨(22, 8, 16, 3), [
  (22, 8, 16)
]⟩
theorem g05_07_valid : groupValid g05_07 = true := by decide +kernel

def g05_08 : Group := ⟨(22, 14, 10, 4), [
  (22, 14, 10)
]⟩
theorem g05_08_valid : groupValid g05_08 = true := by decide +kernel

def g05_09 : Group := ⟨(22, 16, 9, 4), [
  (22, 16, 9)
]⟩
theorem g05_09_valid : groupValid g05_09 = true := by decide +kernel

def g05_10 : Group := ⟨(22, 19, 8, 5), [
  (22, 19, 8)
]⟩
theorem g05_10_valid : groupValid g05_10 = true := by decide +kernel

def g05_11 : Group := ⟨(22, 24, 7, 10), [
  (22, 23, 7), (22, 24, 7)
]⟩
theorem g05_11_valid : groupValid g05_11 = true := by decide +kernel

def chunk05 : List Group := [g05_00, g05_01, g05_02, g05_03, g05_04, g05_05, g05_06, g05_07, g05_08, g05_09, g05_10, g05_11]
theorem chunk05_valid : (chunk05).all groupValid = true := by
  simp only [chunk05, List.all_cons, List.all_nil, g05_00_valid, g05_01_valid, g05_02_valid, g05_03_valid, g05_04_valid, g05_05_valid, g05_06_valid, g05_07_valid, g05_08_valid, g05_09_valid, g05_10_valid, g05_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
