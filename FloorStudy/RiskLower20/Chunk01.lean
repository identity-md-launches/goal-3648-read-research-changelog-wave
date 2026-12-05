import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g01_00 : Group := ⟨(14, 16, 14, 72), [
  (14, 15, 14), (14, 16, 14)
]⟩
theorem g01_00_valid : groupValid g01_00 = true := by decide +kernel

def g01_01 : Group := ⟨(14, 18, 13, 66), [
  (4, 18, 13), (14, 17, 13)
]⟩
theorem g01_01_valid : groupValid g01_01 = true := by decide +kernel

def g01_02 : Group := ⟨(15, 11, 16, 27), [
  (15, 11, 16)
]⟩
theorem g01_02_valid : groupValid g01_02 = true := by decide +kernel

def g01_03 : Group := ⟨(15, 13, 15, 45), [
  (15, 13, 15)
]⟩
theorem g01_03_valid : groupValid g01_03 = true := by decide +kernel

def g01_04 : Group := ⟨(15, 14, 14, 34), [
  (15, 14, 14)
]⟩
theorem g01_04_valid : groupValid g01_04 = true := by decide +kernel

def g01_05 : Group := ⟨(15, 16, 13, 37), [
  (15, 15, 13), (15, 16, 13)
]⟩
theorem g01_05_valid : groupValid g01_05 = true := by decide +kernel

def g01_06 : Group := ⟨(15, 19, 12, 50), [
  (8, 19, 12), (15, 17, 12), (15, 18, 12)
]⟩
theorem g01_06_valid : groupValid g01_06 = true := by decide +kernel

def g01_07 : Group := ⟨(15, 21, 11, 34), [
  (2, 21, 11), (14, 20, 11), (15, 21, 10)
]⟩
theorem g01_07_valid : groupValid g01_07 = true := by decide +kernel

def g01_08 : Group := ⟨(16, 9, 18, 17), [
  (16, 9, 18)
]⟩
theorem g01_08_valid : groupValid g01_08 = true := by decide +kernel

def g01_09 : Group := ⟨(16, 10, 17, 25), [
  (16, 10, 17)
]⟩
theorem g01_09_valid : groupValid g01_09 = true := by decide +kernel

def g01_10 : Group := ⟨(16, 12, 15, 35), [
  (16, 12, 15)
]⟩
theorem g01_10_valid : groupValid g01_10 = true := by decide +kernel

def g01_11 : Group := ⟨(16, 13, 14, 22), [
  (16, 13, 14)
]⟩
theorem g01_11_valid : groupValid g01_11 = true := by decide +kernel

def chunk01 : List Group := [g01_00, g01_01, g01_02, g01_03, g01_04, g01_05, g01_06, g01_07, g01_08, g01_09, g01_10, g01_11]
theorem chunk01_valid : (chunk01).all groupValid = true := by
  simp only [chunk01, List.all_cons, List.all_nil, g01_00_valid, g01_01_valid, g01_02_valid, g01_03_valid, g01_04_valid, g01_05_valid, g01_06_valid, g01_07_valid, g01_08_valid, g01_09_valid, g01_10_valid, g01_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
