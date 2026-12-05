import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g24_00 : Group := ⟨(88, 4, 14, 1), [
  (88, 4, 14)
]⟩
theorem g24_00_valid : groupValid g24_00 = true := by decide +kernel

def g24_01 : Group := ⟨(88, 5, 11, 1), [
  (88, 5, 11)
]⟩
theorem g24_01_valid : groupValid g24_01 = true := by decide +kernel

def g24_02 : Group := ⟨(89, 19, 2, 1), [
  (89, 19, 2)
]⟩
theorem g24_02_valid : groupValid g24_02 = true := by decide +kernel

def g24_03 : Group := ⟨(89, 31, 1, 1), [
  (89, 31, 1)
]⟩
theorem g24_03_valid : groupValid g24_03 = true := by decide +kernel

def g24_04 : Group := ⟨(90, 14, 3, 1), [
  (90, 14, 3)
]⟩
theorem g24_04_valid : groupValid g24_04 = true := by decide +kernel

def g24_05 : Group := ⟨(91, 7, 7, 1), [
  (91, 7, 7)
]⟩
theorem g24_05_valid : groupValid g24_05 = true := by decide +kernel

def g24_06 : Group := ⟨(91, 8, 6, 1), [
  (91, 8, 6)
]⟩
theorem g24_06_valid : groupValid g24_06 = true := by decide +kernel

def g24_07 : Group := ⟨(91, 11, 4, 1), [
  (91, 11, 4)
]⟩
theorem g24_07_valid : groupValid g24_07 = true := by decide +kernel

def g24_08 : Group := ⟨(91, 30, 1, 1), [
  (91, 30, 1)
]⟩
theorem g24_08_valid : groupValid g24_08 = true := by decide +kernel

def g24_09 : Group := ⟨(92, 4, 13, 1), [
  (92, 4, 13)
]⟩
theorem g24_09_valid : groupValid g24_09 = true := by decide +kernel

def g24_10 : Group := ⟨(92, 18, 2, 1), [
  (92, 18, 2)
]⟩
theorem g24_10_valid : groupValid g24_10 = true := by decide +kernel

def g24_11 : Group := ⟨(93, 5, 10, 1), [
  (93, 5, 10)
]⟩
theorem g24_11_valid : groupValid g24_11 = true := by decide +kernel

def chunk24 : List Group := [g24_00, g24_01, g24_02, g24_03, g24_04, g24_05, g24_06, g24_07, g24_08, g24_09, g24_10, g24_11]
theorem chunk24_valid : (chunk24).all groupValid = true := by
  simp only [chunk24, List.all_cons, List.all_nil, g24_00_valid, g24_01_valid, g24_02_valid, g24_03_valid, g24_04_valid, g24_05_valid, g24_06_valid, g24_07_valid, g24_08_valid, g24_09_valid, g24_10_valid, g24_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
