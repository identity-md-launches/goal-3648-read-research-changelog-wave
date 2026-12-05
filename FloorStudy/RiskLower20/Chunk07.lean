import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g07_00 : Group := ⟨(24, 17, 8, 4), [
  (24, 17, 8)
]⟩
theorem g07_00_valid : groupValid g07_00 = true := by decide +kernel

def g07_01 : Group := ⟨(24, 21, 7, 5), [
  (24, 21, 7)
]⟩
theorem g07_01_valid : groupValid g07_01 = true := by decide +kernel

def g07_02 : Group := ⟨(24, 27, 6, 7), [
  (24, 26, 6), (24, 27, 6)
]⟩
theorem g07_02_valid : groupValid g07_02 = true := by decide +kernel

def g07_03 : Group := ⟨(24, 39, 5, 8), [
  (24, 36, 5)
]⟩
theorem g07_03_valid : groupValid g07_03 = true := by decide +kernel

def g07_04 : Group := ⟨(25, 20, 7, 5), [
  (25, 20, 7)
]⟩
theorem g07_04_valid : groupValid g07_04 = true := by decide +kernel

def g07_05 : Group := ⟨(25, 25, 6, 5), [
  (25, 25, 6)
]⟩
theorem g07_05_valid : groupValid g07_05 = true := by decide +kernel

def g07_06 : Group := ⟨(25, 36, 5, 9), [
  (25, 34, 5), (25, 35, 5)
]⟩
theorem g07_06_valid : groupValid g07_06 = true := by decide +kernel

def g07_07 : Group := ⟨(26, 7, 17, 2), [
  (26, 7, 17)
]⟩
theorem g07_07_valid : groupValid g07_07 = true := by decide +kernel

def g07_08 : Group := ⟨(26, 8, 15, 3), [
  (26, 8, 15)
]⟩
theorem g07_08_valid : groupValid g07_08 = true := by decide +kernel

def g07_09 : Group := ⟨(26, 10, 12, 2), [
  (26, 10, 12)
]⟩
theorem g07_09_valid : groupValid g07_09 = true := by decide +kernel

def g07_10 : Group := ⟨(26, 11, 11, 2), [
  (26, 11, 11)
]⟩
theorem g07_10_valid : groupValid g07_10 = true := by decide +kernel

def g07_11 : Group := ⟨(26, 14, 9, 3), [
  (26, 14, 9)
]⟩
theorem g07_11_valid : groupValid g07_11 = true := by decide +kernel

def chunk07 : List Group := [g07_00, g07_01, g07_02, g07_03, g07_04, g07_05, g07_06, g07_07, g07_08, g07_09, g07_10, g07_11]
theorem chunk07_valid : (chunk07).all groupValid = true := by
  simp only [chunk07, List.all_cons, List.all_nil, g07_00_valid, g07_01_valid, g07_02_valid, g07_03_valid, g07_04_valid, g07_05_valid, g07_06_valid, g07_07_valid, g07_08_valid, g07_09_valid, g07_10_valid, g07_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
