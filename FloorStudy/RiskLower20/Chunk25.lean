import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g25_00 : Group := ⟨(93, 6, 8, 1), [
  (93, 6, 8)
]⟩
theorem g25_00_valid : groupValid g25_00 = true := by decide +kernel

def g25_01 : Group := ⟨(93, 9, 5, 1), [
  (93, 9, 5)
]⟩
theorem g25_01_valid : groupValid g25_01 = true := by decide +kernel

def g25_02 : Group := ⟨(93, 29, 1, 1), [
  (93, 29, 1)
]⟩
theorem g25_02_valid : groupValid g25_02 = true := by decide +kernel

def g25_03 : Group := ⟨(94, 13, 3, 1), [
  (94, 13, 3)
]⟩
theorem g25_03_valid : groupValid g25_03 = true := by decide +kernel

def g25_04 : Group := ⟨(95, 28, 1, 1), [
  (95, 28, 1)
]⟩
theorem g25_04_valid : groupValid g25_04 = true := by decide +kernel

def g25_05 : Group := ⟨(96, 4, 12, 1), [
  (96, 4, 12)
]⟩
theorem g25_05_valid : groupValid g25_05 = true := by decide +kernel

def g25_06 : Group := ⟨(96, 10, 4, 1), [
  (96, 10, 4)
]⟩
theorem g25_06_valid : groupValid g25_06 = true := by decide +kernel

def g25_07 : Group := ⟨(96, 17, 2, 1), [
  (96, 17, 2)
]⟩
theorem g25_07_valid : groupValid g25_07 = true := by decide +kernel

def g25_08 : Group := ⟨(97, 27, 1, 1), [
  (97, 27, 1)
]⟩
theorem g25_08_valid : groupValid g25_08 = true := by decide +kernel

def g25_09 : Group := ⟨(98, 5, 9, 1), [
  (98, 5, 9)
]⟩
theorem g25_09_valid : groupValid g25_09 = true := by decide +kernel

def g25_10 : Group := ⟨(98, 7, 6, 1), [
  (98, 7, 6)
]⟩
theorem g25_10_valid : groupValid g25_10 = true := by decide +kernel

def g25_11 : Group := ⟨(98, 12, 3, 1), [
  (98, 12, 3)
]⟩
theorem g25_11_valid : groupValid g25_11 = true := by decide +kernel

def chunk25 : List Group := [g25_00, g25_01, g25_02, g25_03, g25_04, g25_05, g25_06, g25_07, g25_08, g25_09, g25_10, g25_11]
theorem chunk25_valid : (chunk25).all groupValid = true := by
  simp only [chunk25, List.all_cons, List.all_nil, g25_00_valid, g25_01_valid, g25_02_valid, g25_03_valid, g25_04_valid, g25_05_valid, g25_06_valid, g25_07_valid, g25_08_valid, g25_09_valid, g25_10_valid, g25_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
