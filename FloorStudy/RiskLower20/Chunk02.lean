import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g02_00 : Group := ⟨(16, 14, 13, 17), [
  (16, 14, 13)
]⟩
theorem g02_00_valid : groupValid g02_00 = true := by decide +kernel

def g02_01 : Group := ⟨(16, 16, 12, 19), [
  (16, 16, 12)
]⟩
theorem g02_01_valid : groupValid g02_01 = true := by decide +kernel

def g02_02 : Group := ⟨(16, 19, 11, 23), [
  (16, 18, 11), (16, 19, 11)
]⟩
theorem g02_02_valid : groupValid g02_02 = true := by decide +kernel

def g02_03 : Group := ⟨(16, 22, 10, 21), [
  (11, 22, 10)
]⟩
theorem g02_03_valid : groupValid g02_03 = true := by decide +kernel

def g02_04 : Group := ⟨(17, 9, 17, 9), [
  (17, 9, 17)
]⟩
theorem g02_04_valid : groupValid g02_04 = true := by decide +kernel

def g02_05 : Group := ⟨(17, 10, 16, 13), [
  (17, 10, 16)
]⟩
theorem g02_05_valid : groupValid g02_05 = true := by decide +kernel

def g02_06 : Group := ⟨(17, 11, 15, 15), [
  (17, 11, 15)
]⟩
theorem g02_06_valid : groupValid g02_06 = true := by decide +kernel

def g02_07 : Group := ⟨(17, 12, 14, 14), [
  (17, 12, 14)
]⟩
theorem g02_07_valid : groupValid g02_07 = true := by decide +kernel

def g02_08 : Group := ⟨(17, 13, 13, 12), [
  (17, 13, 13)
]⟩
theorem g02_08_valid : groupValid g02_08 = true := by decide +kernel

def g02_09 : Group := ⟨(17, 15, 12, 15), [
  (17, 15, 12)
]⟩
theorem g02_09_valid : groupValid g02_09 = true := by decide +kernel

def g02_10 : Group := ⟨(17, 17, 11, 15), [
  (17, 17, 11)
]⟩
theorem g02_10_valid : groupValid g02_10 = true := by decide +kernel

def g02_11 : Group := ⟨(17, 20, 10, 16), [
  (17, 19, 10), (17, 20, 10)
]⟩
theorem g02_11_valid : groupValid g02_11 = true := by decide +kernel

def chunk02 : List Group := [g02_00, g02_01, g02_02, g02_03, g02_04, g02_05, g02_06, g02_07, g02_08, g02_09, g02_10, g02_11]
theorem chunk02_valid : (chunk02).all groupValid = true := by
  simp only [chunk02, List.all_cons, List.all_nil, g02_00_valid, g02_01_valid, g02_02_valid, g02_03_valid, g02_04_valid, g02_05_valid, g02_06_valid, g02_07_valid, g02_08_valid, g02_09_valid, g02_10_valid, g02_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
