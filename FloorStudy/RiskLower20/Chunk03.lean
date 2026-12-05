import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g03_00 : Group := ⟨(17, 25, 9, 23), [
  (2, 25, 9), (12, 24, 9), (15, 23, 9)
]⟩
theorem g03_00_valid : groupValid g03_00 = true := by decide +kernel

def g03_01 : Group := ⟨(18, 8, 18, 6), [
  (18, 8, 18)
]⟩
theorem g03_01_valid : groupValid g03_01 = true := by decide +kernel

def g03_02 : Group := ⟨(18, 10, 15, 7), [
  (18, 10, 15)
]⟩
theorem g03_02_valid : groupValid g03_02 = true := by decide +kernel

def g03_03 : Group := ⟨(18, 11, 14, 7), [
  (18, 11, 14)
]⟩
theorem g03_03_valid : groupValid g03_03 = true := by decide +kernel

def g03_04 : Group := ⟨(18, 12, 13, 7), [
  (18, 12, 13)
]⟩
theorem g03_04_valid : groupValid g03_04 = true := by decide +kernel

def g03_05 : Group := ⟨(18, 14, 12, 12), [
  (18, 14, 12)
]⟩
theorem g03_05_valid : groupValid g03_05 = true := by decide +kernel

def g03_06 : Group := ⟨(18, 16, 11, 14), [
  (18, 15, 11), (18, 16, 11)
]⟩
theorem g03_06_valid : groupValid g03_06 = true := by decide +kernel

def g03_07 : Group := ⟨(18, 18, 10, 11), [
  (18, 18, 10)
]⟩
theorem g03_07_valid : groupValid g03_07 = true := by decide +kernel

def g03_08 : Group := ⟨(18, 22, 9, 15), [
  (18, 21, 9), (18, 22, 9)
]⟩
theorem g03_08_valid : groupValid g03_08 = true := by decide +kernel

def g03_09 : Group := ⟨(18, 27, 8, 14), [
  (8, 27, 8), (15, 26, 8), (18, 25, 8)
]⟩
theorem g03_09_valid : groupValid g03_09 = true := by decide +kernel

def g03_10 : Group := ⟨(19, 9, 16, 6), [
  (19, 9, 16)
]⟩
theorem g03_10_valid : groupValid g03_10 = true := by decide +kernel

def g03_11 : Group := ⟨(19, 13, 12, 8), [
  (19, 13, 12)
]⟩
theorem g03_11_valid : groupValid g03_11 = true := by decide +kernel

def chunk03 : List Group := [g03_00, g03_01, g03_02, g03_03, g03_04, g03_05, g03_06, g03_07, g03_08, g03_09, g03_10, g03_11]
theorem chunk03_valid : (chunk03).all groupValid = true := by
  simp only [chunk03, List.all_cons, List.all_nil, g03_00_valid, g03_01_valid, g03_02_valid, g03_03_valid, g03_04_valid, g03_05_valid, g03_06_valid, g03_07_valid, g03_08_valid, g03_09_valid, g03_10_valid, g03_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
