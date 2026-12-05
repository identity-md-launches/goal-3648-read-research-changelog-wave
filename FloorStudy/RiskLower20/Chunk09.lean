import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g09_00 : Group := ⟨(28, 22, 6, 4), [
  (28, 22, 6)
]⟩
theorem g09_00_valid : groupValid g09_00 = true := by decide +kernel

def g09_01 : Group := ⟨(28, 29, 5, 5), [
  (28, 28, 5), (28, 29, 5)
]⟩
theorem g09_01_valid : groupValid g09_01 = true := by decide +kernel

def g09_02 : Group := ⟨(29, 13, 9, 3), [
  (29, 13, 9)
]⟩
theorem g09_02_valid : groupValid g09_02 = true := by decide +kernel

def g09_03 : Group := ⟨(29, 17, 7, 2), [
  (29, 17, 7)
]⟩
theorem g09_03_valid : groupValid g09_03 = true := by decide +kernel

def g09_04 : Group := ⟨(29, 21, 6, 3), [
  (29, 21, 6)
]⟩
theorem g09_04_valid : groupValid g09_04 = true := by decide +kernel

def g09_05 : Group := ⟨(29, 27, 5, 4), [
  (29, 27, 5)
]⟩
theorem g09_05_valid : groupValid g09_05 = true := by decide +kernel

def g09_06 : Group := ⟨(29, 43, 4, 6), [
  (29, 41, 4), (29, 42, 4)
]⟩
theorem g09_06_valid : groupValid g09_06 = true := by decide +kernel

def g09_07 : Group := ⟨(30, 7, 16, 2), [
  (30, 7, 16)
]⟩
theorem g09_07_valid : groupValid g09_07 = true := by decide +kernel

def g09_08 : Group := ⟨(30, 8, 14, 2), [
  (30, 8, 14)
]⟩
theorem g09_08_valid : groupValid g09_08 = true := by decide +kernel

def g09_09 : Group := ⟨(30, 20, 6, 3), [
  (30, 20, 6)
]⟩
theorem g09_09_valid : groupValid g09_09 = true := by decide +kernel

def g09_10 : Group := ⟨(30, 26, 5, 3), [
  (30, 26, 5)
]⟩
theorem g09_10_valid : groupValid g09_10 = true := by decide +kernel

def g09_11 : Group := ⟨(30, 40, 4, 5), [
  (30, 38, 4), (30, 39, 4), (30, 40, 4)
]⟩
theorem g09_11_valid : groupValid g09_11 = true := by decide +kernel

def chunk09 : List Group := [g09_00, g09_01, g09_02, g09_03, g09_04, g09_05, g09_06, g09_07, g09_08, g09_09, g09_10, g09_11]
theorem chunk09_valid : (chunk09).all groupValid = true := by
  simp only [chunk09, List.all_cons, List.all_nil, g09_00_valid, g09_01_valid, g09_02_valid, g09_03_valid, g09_04_valid, g09_05_valid, g09_06_valid, g09_07_valid, g09_08_valid, g09_09_valid, g09_10_valid, g09_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
