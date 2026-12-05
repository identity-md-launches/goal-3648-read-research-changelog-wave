import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g13_00 : Group := ⟨(39, 12, 8, 2), [
  (39, 12, 8)
]⟩
theorem g13_00_valid : groupValid g13_00 = true := by decide +kernel

def g13_01 : Group := ⟨(39, 20, 5, 2), [
  (39, 20, 5)
]⟩
theorem g13_01_valid : groupValid g13_01 = true := by decide +kernel

def g13_02 : Group := ⟨(39, 26, 4, 2), [
  (39, 26, 4)
]⟩
theorem g13_02_valid : groupValid g13_02 = true := by decide +kernel

def g13_03 : Group := ⟨(39, 43, 3, 3), [
  (39, 42, 3), (39, 43, 3)
]⟩
theorem g13_03_valid : groupValid g13_03 = true := by decide +kernel

def g13_04 : Group := ⟨(40, 16, 6, 2), [
  (40, 16, 6)
]⟩
theorem g13_04_valid : groupValid g13_04 = true := by decide +kernel

def g13_05 : Group := ⟨(40, 41, 3, 3), [
  (40, 40, 3), (40, 41, 3)
]⟩
theorem g13_05_valid : groupValid g13_05 = true := by decide +kernel

def g13_06 : Group := ⟨(41, 19, 5, 2), [
  (41, 19, 5)
]⟩
theorem g13_06_valid : groupValid g13_06 = true := by decide +kernel

def g13_07 : Group := ⟨(41, 25, 4, 2), [
  (41, 25, 4)
]⟩
theorem g13_07_valid : groupValid g13_07 = true := by decide +kernel

def g13_08 : Group := ⟨(41, 39, 3, 3), [
  (41, 38, 3), (41, 39, 3)
]⟩
theorem g13_08_valid : groupValid g13_08 = true := by decide +kernel

def g13_09 : Group := ⟨(42, 7, 14, 1), [
  (42, 7, 14)
]⟩
theorem g13_09_valid : groupValid g13_09 = true := by decide +kernel

def g13_10 : Group := ⟨(42, 13, 7, 2), [
  (42, 13, 7)
]⟩
theorem g13_10_valid : groupValid g13_10 = true := by decide +kernel

def g13_11 : Group := ⟨(42, 24, 4, 2), [
  (42, 24, 4)
]⟩
theorem g13_11_valid : groupValid g13_11 = true := by decide +kernel

def chunk13 : List Group := [g13_00, g13_01, g13_02, g13_03, g13_04, g13_05, g13_06, g13_07, g13_08, g13_09, g13_10, g13_11]
theorem chunk13_valid : (chunk13).all groupValid = true := by
  simp only [chunk13, List.all_cons, List.all_nil, g13_00_valid, g13_01_valid, g13_02_valid, g13_03_valid, g13_04_valid, g13_05_valid, g13_06_valid, g13_07_valid, g13_08_valid, g13_09_valid, g13_10_valid, g13_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
