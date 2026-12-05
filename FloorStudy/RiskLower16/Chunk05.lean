import FloorStudy.RiskLower16.Groups

namespace FloorStudy.RiskLower16
set_option maxRecDepth 4096
set_option maxHeartbeats 0

def g05_0 : Group := ⟨(17, 9, 15, 4), [
  (16, 9, 15, 3), (17, 7, 15, 1), (17, 8, 13, 1), (17, 8, 14, 1), (17, 8, 15, 2),
  (17, 9, 12, 1), (17, 9, 13, 2), (17, 9, 14, 2), (17, 9, 15, 4)
]⟩
theorem g05_0_valid : groupValid g05_0 = true := by decide +kernel

def g05_1 : Group := ⟨(17, 13, 11, 5), [
  (17, 10, 10, 1), (17, 10, 11, 1), (17, 11, 9, 1), (17, 11, 10, 1), (17, 11, 11, 2),
  (17, 12, 9, 1), (17, 12, 10, 2), (17, 12, 11, 3), (17, 13, 8, 1), (17, 13, 9, 2),
  (17, 13, 10, 2), (17, 13, 11, 5)
]⟩
theorem g05_1_valid : groupValid g05_1 = true := by decide +kernel

def g05_2 : Group := ⟨(17, 15, 10, 7), [
  (16, 15, 10, 5), (17, 14, 8, 2), (17, 14, 9, 2), (17, 14, 10, 3), (17, 15, 7, 1),
  (17, 15, 8, 2), (17, 15, 9, 3), (17, 15, 10, 7)
]⟩
theorem g05_2_valid : groupValid g05_2 = true := by decide +kernel

def g05_3 : Group := ⟨(17, 17, 9, 6), [
  (17, 16, 7, 2), (17, 16, 8, 2), (17, 16, 9, 4), (17, 17, 6, 1), (17, 17, 7, 2),
  (17, 17, 8, 3), (17, 17, 9, 6)
]⟩
theorem g05_3_valid : groupValid g05_3 = true := by decide +kernel

def g05_4 : Group := ⟨(17, 20, 8, 6), [
  (17, 18, 6, 2), (17, 18, 7, 2), (17, 18, 8, 3), (17, 19, 6, 2), (17, 19, 7, 2),
  (17, 19, 8, 4), (17, 20, 6, 2), (17, 20, 7, 3), (17, 20, 8, 6)
]⟩
theorem g05_4_valid : groupValid g05_4 = true := by decide +kernel

def g05_5 : Group := ⟨(17, 26, 7, 11), [
  (17, 21, 5, 2), (17, 21, 6, 2), (17, 21, 7, 3), (17, 22, 5, 2), (17, 22, 6, 2),
  (17, 22, 7, 4), (17, 23, 5, 2), (17, 23, 6, 3), (17, 23, 7, 5), (17, 24, 5, 2),
  (17, 24, 6, 3), (17, 25, 5, 2), (17, 25, 6, 3), (17, 25, 7, 7), (17, 26, 5, 2),
  (17, 26, 6, 3), (17, 26, 7, 11)
]⟩
theorem g05_5_valid : groupValid g05_5 = true := by decide +kernel

def g05_6 : Group := ⟨(18, 8, 16, 3), [
  (17, 7, 16, 1), (17, 8, 16, 2), (18, 7, 15, 1), (18, 7, 16, 1), (18, 8, 13, 1),
  (18, 8, 14, 1), (18, 8, 15, 2), (18, 8, 16, 3)
]⟩
theorem g05_6_valid : groupValid g05_6 = true := by decide +kernel

def g05_7 : Group := ⟨(18, 14, 10, 4), [
  (18, 10, 10, 1), (18, 11, 9, 1), (18, 11, 10, 1), (18, 12, 8, 1), (18, 12, 9, 1),
  (18, 12, 10, 2), (18, 13, 8, 1), (18, 13, 9, 2), (18, 13, 10, 2), (18, 14, 7, 1),
  (18, 14, 8, 2), (18, 14, 9, 2), (18, 14, 10, 4)
]⟩
theorem g05_7_valid : groupValid g05_7 = true := by decide +kernel

def g05_8 : Group := ⟨(18, 16, 9, 4), [
  (18, 15, 7, 1), (18, 15, 8, 2), (18, 15, 9, 3), (18, 16, 7, 2), (18, 16, 8, 2),
  (18, 16, 9, 4)
]⟩
theorem g05_8_valid : groupValid g05_8 = true := by decide +kernel

def g05_9 : Group := ⟨(18, 19, 8, 5), [
  (18, 17, 6, 1), (18, 17, 7, 2), (18, 17, 8, 3), (18, 18, 6, 2), (18, 18, 7, 2),
  (18, 18, 8, 4), (18, 19, 6, 2), (18, 19, 7, 2), (18, 19, 8, 5)
]⟩
theorem g05_9_valid : groupValid g05_9 = true := by decide +kernel

def chunk05 : List Group := [g05_0, g05_1, g05_2, g05_3, g05_4, g05_5, g05_6, g05_7, g05_8, g05_9]
theorem chunk05_valid : (chunk05).all groupValid = true := by
  simp only [chunk05, List.all_cons, List.all_nil, g05_0_valid, g05_1_valid, g05_2_valid, g05_3_valid, g05_4_valid, g05_5_valid, g05_6_valid, g05_7_valid, g05_8_valid, g05_9_valid, Bool.true_and]

end FloorStudy.RiskLower16
