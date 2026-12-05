import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g14_00 : Group := ⟨(42, 37, 3, 3), [
  (42, 36, 3), (42, 37, 3)
]⟩
theorem g14_00_valid : groupValid g14_00 = true := by decide +kernel

def g14_01 : Group := ⟨(43, 8, 12, 1), [
  (43, 8, 12)
]⟩
theorem g14_01_valid : groupValid g14_01 = true := by decide +kernel

def g14_02 : Group := ⟨(43, 15, 6, 2), [
  (43, 15, 6)
]⟩
theorem g14_02_valid : groupValid g14_02 = true := by decide +kernel

def g14_03 : Group := ⟨(43, 18, 5, 2), [
  (43, 18, 5)
]⟩
theorem g14_03_valid : groupValid g14_03 = true := by decide +kernel

def g14_04 : Group := ⟨(43, 35, 3, 3), [
  (43, 35, 3)
]⟩
theorem g14_04_valid : groupValid g14_04 = true := by decide +kernel

def g14_05 : Group := ⟨(44, 23, 4, 2), [
  (44, 23, 4)
]⟩
theorem g14_05_valid : groupValid g14_05 = true := by decide +kernel

def g14_06 : Group := ⟨(44, 34, 3, 3), [
  (44, 34, 3)
]⟩
theorem g14_06_valid : groupValid g14_06 = true := by decide +kernel

def g14_07 : Group := ⟨(45, 6, 16, 1), [
  (45, 6, 16)
]⟩
theorem g14_07_valid : groupValid g14_07 = true := by decide +kernel

def g14_08 : Group := ⟨(45, 33, 3, 3), [
  (45, 33, 3)
]⟩
theorem g14_08_valid : groupValid g14_08 = true := by decide +kernel

def g14_09 : Group := ⟨(46, 10, 9, 1), [
  (46, 10, 9)
]⟩
theorem g14_09_valid : groupValid g14_09 = true := by decide +kernel

def g14_10 : Group := ⟨(46, 17, 5, 2), [
  (46, 17, 5)
]⟩
theorem g14_10_valid : groupValid g14_10 = true := by decide +kernel

def g14_11 : Group := ⟨(46, 22, 4, 2), [
  (46, 22, 4)
]⟩
theorem g14_11_valid : groupValid g14_11 = true := by decide +kernel

def chunk14 : List Group := [g14_00, g14_01, g14_02, g14_03, g14_04, g14_05, g14_06, g14_07, g14_08, g14_09, g14_10, g14_11]
theorem chunk14_valid : (chunk14).all groupValid = true := by
  simp only [chunk14, List.all_cons, List.all_nil, g14_00_valid, g14_01_valid, g14_02_valid, g14_03_valid, g14_04_valid, g14_05_valid, g14_06_valid, g14_07_valid, g14_08_valid, g14_09_valid, g14_10_valid, g14_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
