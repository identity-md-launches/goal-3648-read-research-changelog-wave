import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g17_00 : Group := ⟨(54, 15, 5, 1), [
  (54, 15, 5)
]⟩
theorem g17_00_valid : groupValid g17_00 = true := by decide +kernel

def g17_01 : Group := ⟨(54, 18, 4, 1), [
  (54, 18, 4)
]⟩
theorem g17_01_valid : groupValid g17_01 = true := by decide +kernel

def g17_02 : Group := ⟨(54, 25, 3, 2), [
  (54, 25, 3)
]⟩
theorem g17_02_valid : groupValid g17_02 = true := by decide +kernel

def g17_03 : Group := ⟨(54, 49, 2, 3), [
  (54, 47, 2), (54, 48, 2), (54, 49, 2)
]⟩
theorem g17_03_valid : groupValid g17_03 = true := by decide +kernel

def g17_04 : Group := ⟨(55, 24, 3, 2), [
  (55, 24, 3)
]⟩
theorem g17_04_valid : groupValid g17_04 = true := by decide +kernel

def g17_05 : Group := ⟨(55, 46, 2, 2), [
  (55, 45, 2), (55, 46, 2)
]⟩
theorem g17_05_valid : groupValid g17_05 = true := by decide +kernel

def g17_06 : Group := ⟨(56, 7, 12, 1), [
  (56, 7, 12)
]⟩
theorem g17_06_valid : groupValid g17_06 = true := by decide +kernel

def g17_07 : Group := ⟨(56, 9, 9, 1), [
  (56, 9, 9)
]⟩
theorem g17_07_valid : groupValid g17_07 = true := by decide +kernel

def g17_08 : Group := ⟨(56, 10, 8, 1), [
  (56, 10, 8)
]⟩
theorem g17_08_valid : groupValid g17_08 = true := by decide +kernel

def g17_09 : Group := ⟨(56, 23, 3, 2), [
  (56, 23, 3)
]⟩
theorem g17_09_valid : groupValid g17_09 = true := by decide +kernel

def g17_10 : Group := ⟨(56, 44, 2, 2), [
  (56, 43, 2), (56, 44, 2)
]⟩
theorem g17_10_valid : groupValid g17_10 = true := by decide +kernel

def g17_11 : Group := ⟨(57, 6, 14, 1), [
  (57, 6, 14)
]⟩
theorem g17_11_valid : groupValid g17_11 = true := by decide +kernel

def chunk17 : List Group := [g17_00, g17_01, g17_02, g17_03, g17_04, g17_05, g17_06, g17_07, g17_08, g17_09, g17_10, g17_11]
theorem chunk17_valid : (chunk17).all groupValid = true := by
  simp only [chunk17, List.all_cons, List.all_nil, g17_00_valid, g17_01_valid, g17_02_valid, g17_03_valid, g17_04_valid, g17_05_valid, g17_06_valid, g17_07_valid, g17_08_valid, g17_09_valid, g17_10_valid, g17_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
