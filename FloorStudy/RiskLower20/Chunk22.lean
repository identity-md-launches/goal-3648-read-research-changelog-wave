import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g22_00 : Group := ⟨(77, 7, 9, 1), [
  (77, 7, 9)
]⟩
theorem g22_00_valid : groupValid g22_00 = true := by decide +kernel

def g22_01 : Group := ⟨(77, 17, 3, 1), [
  (77, 17, 3)
]⟩
theorem g22_01_valid : groupValid g22_01 = true := by decide +kernel

def g22_02 : Group := ⟨(78, 5, 13, 1), [
  (78, 5, 13)
]⟩
theorem g22_02_valid : groupValid g22_02 = true := by decide +kernel

def g22_03 : Group := ⟨(79, 22, 2, 1), [
  (79, 22, 2)
]⟩
theorem g22_03_valid : groupValid g22_03 = true := by decide +kernel

def g22_04 : Group := ⟨(80, 4, 16, 1), [
  (80, 4, 16)
]⟩
theorem g22_04_valid : groupValid g22_04 = true := by decide +kernel

def g22_05 : Group := ⟨(80, 11, 5, 1), [
  (80, 11, 5)
]⟩
theorem g22_05_valid : groupValid g22_05 = true := by decide +kernel

def g22_06 : Group := ⟨(80, 13, 4, 1), [
  (80, 13, 4)
]⟩
theorem g22_06_valid : groupValid g22_06 = true := by decide +kernel

def g22_07 : Group := ⟨(81, 6, 10, 1), [
  (81, 6, 10)
]⟩
theorem g22_07_valid : groupValid g22_07 = true := by decide +kernel

def g22_08 : Group := ⟨(81, 16, 3, 1), [
  (81, 16, 3)
]⟩
theorem g22_08_valid : groupValid g22_08 = true := by decide +kernel

def g22_09 : Group := ⟨(83, 5, 12, 1), [
  (83, 5, 12)
]⟩
theorem g22_09_valid : groupValid g22_09 = true := by decide +kernel

def g22_10 : Group := ⟨(83, 8, 7, 1), [
  (83, 8, 7)
]⟩
theorem g22_10_valid : groupValid g22_10 = true := by decide +kernel

def g22_11 : Group := ⟨(83, 21, 2, 1), [
  (83, 21, 2)
]⟩
theorem g22_11_valid : groupValid g22_11 = true := by decide +kernel

def chunk22 : List Group := [g22_00, g22_01, g22_02, g22_03, g22_04, g22_05, g22_06, g22_07, g22_08, g22_09, g22_10, g22_11]
theorem chunk22_valid : (chunk22).all groupValid = true := by
  simp only [chunk22, List.all_cons, List.all_nil, g22_00_valid, g22_01_valid, g22_02_valid, g22_03_valid, g22_04_valid, g22_05_valid, g22_06_valid, g22_07_valid, g22_08_valid, g22_09_valid, g22_10_valid, g22_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
