import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g04_00 : Group := ⟨(19, 17, 10, 11), [
  (19, 16, 10), (19, 17, 10)
]⟩
theorem g04_00_valid : groupValid g04_00 = true := by decide +kernel

def g04_01 : Group := ⟨(19, 20, 9, 11), [
  (19, 19, 9), (19, 20, 9)
]⟩
theorem g04_01_valid : groupValid g04_01 = true := by decide +kernel

def g04_02 : Group := ⟨(19, 24, 8, 11), [
  (19, 23, 8), (19, 24, 8)
]⟩
theorem g04_02_valid : groupValid g04_02 = true := by decide +kernel

def g04_03 : Group := ⟨(19, 31, 7, 12), [
  (2, 31, 7), (10, 30, 7), (15, 29, 7), (18, 28, 7)
]⟩
theorem g04_03_valid : groupValid g04_03 = true := by decide +kernel

def g04_04 : Group := ⟨(20, 8, 17, 4), [
  (20, 8, 17)
]⟩
theorem g04_04_valid : groupValid g04_04 = true := by decide +kernel

def g04_05 : Group := ⟨(20, 10, 14, 4), [
  (20, 10, 14)
]⟩
theorem g04_05_valid : groupValid g04_05 = true := by decide +kernel

def g04_06 : Group := ⟨(20, 11, 13, 5), [
  (20, 11, 13)
]⟩
theorem g04_06_valid : groupValid g04_06 = true := by decide +kernel

def g04_07 : Group := ⟨(20, 12, 12, 5), [
  (20, 12, 12)
]⟩
theorem g04_07_valid : groupValid g04_07 = true := by decide +kernel

def g04_08 : Group := ⟨(20, 14, 11, 10), [
  (20, 14, 11)
]⟩
theorem g04_08_valid : groupValid g04_08 = true := by decide +kernel

def g04_09 : Group := ⟨(20, 18, 9, 7), [
  (20, 18, 9)
]⟩
theorem g04_09_valid : groupValid g04_09 = true := by decide +kernel

def g04_10 : Group := ⟨(20, 22, 8, 9), [
  (20, 21, 8), (20, 22, 8)
]⟩
theorem g04_10_valid : groupValid g04_10 = true := by decide +kernel

def g04_11 : Group := ⟨(20, 28, 7, 10), [
  (20, 27, 7)
]⟩
theorem g04_11_valid : groupValid g04_11 = true := by decide +kernel

def chunk04 : List Group := [g04_00, g04_01, g04_02, g04_03, g04_04, g04_05, g04_06, g04_07, g04_08, g04_09, g04_10, g04_11]
theorem chunk04_valid : (chunk04).all groupValid = true := by
  simp only [chunk04, List.all_cons, List.all_nil, g04_00_valid, g04_01_valid, g04_02_valid, g04_03_valid, g04_04_valid, g04_05_valid, g04_06_valid, g04_07_valid, g04_08_valid, g04_09_valid, g04_10_valid, g04_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
