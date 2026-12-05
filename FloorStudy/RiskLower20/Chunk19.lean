import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g19_00 : Group := ⟨(61, 36, 2, 2), [
  (61, 35, 2), (61, 36, 2)
]⟩
theorem g19_00_valid : groupValid g19_00 = true := by decide +kernel

def g19_01 : Group := ⟨(62, 34, 2, 2), [
  (62, 34, 2)
]⟩
theorem g19_01_valid : groupValid g19_01 = true := by decide +kernel

def g19_02 : Group := ⟨(63, 5, 16, 1), [
  (63, 5, 16)
]⟩
theorem g19_02_valid : groupValid g19_02 = true := by decide +kernel

def g19_03 : Group := ⟨(63, 6, 13, 1), [
  (63, 6, 13)
]⟩
theorem g19_03_valid : groupValid g19_03 = true := by decide +kernel

def g19_04 : Group := ⟨(63, 7, 11, 1), [
  (63, 7, 11)
]⟩
theorem g19_04_valid : groupValid g19_04 = true := by decide +kernel

def g19_05 : Group := ⟨(63, 33, 2, 2), [
  (63, 32, 2), (63, 33, 2)
]⟩
theorem g19_05_valid : groupValid g19_05 = true := by decide +kernel

def g19_06 : Group := ⟨(64, 16, 4, 1), [
  (64, 16, 4)
]⟩
theorem g19_06_valid : groupValid g19_06 = true := by decide +kernel

def g19_07 : Group := ⟨(64, 20, 3, 1), [
  (64, 20, 3)
]⟩
theorem g19_07_valid : groupValid g19_07 = true := by decide +kernel

def g19_08 : Group := ⟨(64, 31, 2, 2), [
  (64, 30, 2), (64, 31, 2)
]⟩
theorem g19_08_valid : groupValid g19_08 = true := by decide +kernel

def g19_09 : Group := ⟨(65, 9, 8, 1), [
  (65, 9, 8)
]⟩
theorem g19_09_valid : groupValid g19_09 = true := by decide +kernel

def g19_10 : Group := ⟨(65, 29, 2, 2), [
  (65, 29, 2)
]⟩
theorem g19_10_valid : groupValid g19_10 = true := by decide +kernel

def g19_11 : Group := ⟨(66, 10, 7, 1), [
  (66, 10, 7)
]⟩
theorem g19_11_valid : groupValid g19_11 = true := by decide +kernel

def chunk19 : List Group := [g19_00, g19_01, g19_02, g19_03, g19_04, g19_05, g19_06, g19_07, g19_08, g19_09, g19_10, g19_11]
theorem chunk19_valid : (chunk19).all groupValid = true := by
  simp only [chunk19, List.all_cons, List.all_nil, g19_00_valid, g19_01_valid, g19_02_valid, g19_03_valid, g19_04_valid, g19_05_valid, g19_06_valid, g19_07_valid, g19_08_valid, g19_09_valid, g19_10_valid, g19_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
