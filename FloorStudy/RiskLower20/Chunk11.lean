import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g11_00 : Group := ⟨(33, 33, 4, 4), [
  (33, 32, 4), (33, 33, 4)
]⟩
theorem g11_00_valid : groupValid g11_00 = true := by decide +kernel

def g11_01 : Group := ⟨(34, 6, 18, 2), [
  (34, 6, 18)
]⟩
theorem g11_01_valid : groupValid g11_01 = true := by decide +kernel

def g11_02 : Group := ⟨(34, 18, 6, 2), [
  (34, 18, 6)
]⟩
theorem g11_02_valid : groupValid g11_02 = true := by decide +kernel

def g11_03 : Group := ⟨(34, 31, 4, 3), [
  (34, 31, 4)
]⟩
theorem g11_03_valid : groupValid g11_03 = true := by decide +kernel

def g11_04 : Group := ⟨(35, 7, 15, 1), [
  (35, 7, 15)
]⟩
theorem g11_04_valid : groupValid g11_04 = true := by decide +kernel

def g11_05 : Group := ⟨(35, 8, 13, 1), [
  (35, 8, 13)
]⟩
theorem g11_05_valid : groupValid g11_05 = true := by decide +kernel

def g11_06 : Group := ⟨(35, 13, 8, 2), [
  (35, 13, 8)
]⟩
theorem g11_06_valid : groupValid g11_06 = true := by decide +kernel

def g11_07 : Group := ⟨(35, 15, 7, 2), [
  (35, 15, 7)
]⟩
theorem g11_07_valid : groupValid g11_07 = true := by decide +kernel

def g11_08 : Group := ⟨(35, 22, 5, 2), [
  (35, 22, 5)
]⟩
theorem g11_08_valid : groupValid g11_08 = true := by decide +kernel

def g11_09 : Group := ⟨(35, 30, 4, 3), [
  (35, 30, 4)
]⟩
theorem g11_09_valid : groupValid g11_09 = true := by decide +kernel

def g11_10 : Group := ⟨(35, 61, 3, 5), [
  (2, 61, 3), (6, 60, 3), (10, 59, 3), (14, 58, 3), (15, 56, 3), (15, 57, 3),
  (18, 55, 3), (22, 54, 3), (26, 53, 3), (30, 50, 3), (30, 51, 3), (30, 52, 3)
]⟩
theorem g11_10_valid : groupValid g11_10 = true := by decide +kernel

def g11_11 : Group := ⟨(36, 29, 4, 3), [
  (36, 29, 4)
]⟩
theorem g11_11_valid : groupValid g11_11 = true := by decide +kernel

def chunk11 : List Group := [g11_00, g11_01, g11_02, g11_03, g11_04, g11_05, g11_06, g11_07, g11_08, g11_09, g11_10, g11_11]
theorem chunk11_valid : (chunk11).all groupValid = true := by
  simp only [chunk11, List.all_cons, List.all_nil, g11_00_valid, g11_01_valid, g11_02_valid, g11_03_valid, g11_04_valid, g11_05_valid, g11_06_valid, g11_07_valid, g11_08_valid, g11_09_valid, g11_10_valid, g11_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
