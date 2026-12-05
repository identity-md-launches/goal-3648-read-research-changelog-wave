import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g12_00 : Group := ⟨(36, 56, 3, 5), [
  (36, 49, 3)
]⟩
theorem g12_00_valid : groupValid g12_00 = true := by decide +kernel

def g12_01 : Group := ⟨(37, 10, 10, 2), [
  (37, 10, 10)
]⟩
theorem g12_01_valid : groupValid g12_01 = true := by decide +kernel

def g12_02 : Group := ⟨(37, 11, 9, 2), [
  (37, 11, 9)
]⟩
theorem g12_02_valid : groupValid g12_02 = true := by decide +kernel

def g12_03 : Group := ⟨(37, 17, 6, 2), [
  (37, 17, 6)
]⟩
theorem g12_03_valid : groupValid g12_03 = true := by decide +kernel

def g12_04 : Group := ⟨(37, 21, 5, 2), [
  (37, 21, 5)
]⟩
theorem g12_04_valid : groupValid g12_04 = true := by decide +kernel

def g12_05 : Group := ⟨(37, 28, 4, 3), [
  (37, 28, 4)
]⟩
theorem g12_05_valid : groupValid g12_05 = true := by decide +kernel

def g12_06 : Group := ⟨(37, 50, 3, 4), [
  (37, 47, 3), (37, 48, 3)
]⟩
theorem g12_06_valid : groupValid g12_06 = true := by decide +kernel

def g12_07 : Group := ⟨(38, 14, 7, 2), [
  (38, 14, 7)
]⟩
theorem g12_07_valid : groupValid g12_07 = true := by decide +kernel

def g12_08 : Group := ⟨(38, 27, 4, 3), [
  (38, 27, 4)
]⟩
theorem g12_08_valid : groupValid g12_08 = true := by decide +kernel

def g12_09 : Group := ⟨(38, 46, 3, 4), [
  (38, 44, 3), (38, 45, 3), (38, 46, 3)
]⟩
theorem g12_09_valid : groupValid g12_09 = true := by decide +kernel

def g12_10 : Group := ⟨(39, 6, 17, 1), [
  (39, 6, 17)
]⟩
theorem g12_10_valid : groupValid g12_10 = true := by decide +kernel

def g12_11 : Group := ⟨(39, 9, 11, 2), [
  (39, 9, 11)
]⟩
theorem g12_11_valid : groupValid g12_11 = true := by decide +kernel

def chunk12 : List Group := [g12_00, g12_01, g12_02, g12_03, g12_04, g12_05, g12_06, g12_07, g12_08, g12_09, g12_10, g12_11]
theorem chunk12_valid : (chunk12).all groupValid = true := by
  simp only [chunk12, List.all_cons, List.all_nil, g12_00_valid, g12_01_valid, g12_02_valid, g12_03_valid, g12_04_valid, g12_05_valid, g12_06_valid, g12_07_valid, g12_08_valid, g12_09_valid, g12_10_valid, g12_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
