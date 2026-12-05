import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g23_00 : Group := ⟨(83, 121, 1, 2), [
  (2, 121, 1), (4, 120, 1), (6, 119, 1), (8, 118, 1), (10, 117, 1), (12, 116, 1),
  (14, 115, 1), (15, 111, 1), (15, 112, 1), (15, 113, 1), (15, 114, 1), (16, 110, 1),
  (18, 109, 1), (20, 108, 1), (22, 107, 1), (24, 106, 1), (26, 105, 1), (28, 104, 1),
  (30, 99, 1), (30, 100, 1), (30, 101, 1), (30, 102, 1), (30, 103, 1), (33, 98, 1),
  (36, 96, 1), (36, 97, 1), (39, 95, 1), (42, 93, 1), (42, 94, 1), (45, 88, 1),
  (45, 89, 1), (45, 90, 1), (45, 91, 1), (45, 92, 1), (48, 86, 1), (48, 87, 1),
  (52, 84, 1), (52, 85, 1), (56, 82, 1), (56, 83, 1), (60, 76, 1), (60, 77, 1),
  (60, 78, 1), (60, 79, 1), (60, 80, 1), (60, 81, 1), (65, 73, 1), (65, 74, 1),
  (65, 75, 1), (70, 71, 1), (70, 72, 1), (75, 66, 1), (75, 67, 1), (75, 68, 1),
  (75, 69, 1), (75, 70, 1), (78, 63, 1), (78, 64, 1), (78, 65, 1), (83, 35, 1),
  (83, 36, 1), (83, 37, 1), (83, 38, 1), (83, 39, 1), (83, 40, 1), (83, 41, 1),
  (83, 42, 1), (83, 43, 1), (83, 44, 1), (83, 45, 1), (83, 46, 1), (83, 47, 1),
  (83, 48, 1), (83, 49, 1), (83, 50, 1), (83, 51, 1), (83, 52, 1), (83, 53, 1),
  (83, 54, 1), (83, 55, 1), (83, 56, 1), (83, 57, 1), (83, 58, 1), (83, 59, 1),
  (83, 60, 1), (83, 61, 1), (83, 62, 1)
]⟩
theorem g23_00_valid : groupValid g23_00 = true := by decide +kernel

def g23_01 : Group := ⟨(84, 4, 15, 1), [
  (84, 4, 15)
]⟩
theorem g23_01_valid : groupValid g23_01 = true := by decide +kernel

def g23_02 : Group := ⟨(84, 7, 8, 1), [
  (84, 7, 8)
]⟩
theorem g23_02_valid : groupValid g23_02 = true := by decide +kernel

def g23_03 : Group := ⟨(84, 9, 6, 1), [
  (84, 9, 6)
]⟩
theorem g23_03_valid : groupValid g23_03 = true := by decide +kernel

def g23_04 : Group := ⟨(84, 34, 1, 2), [
  (84, 34, 1)
]⟩
theorem g23_04_valid : groupValid g23_04 = true := by decide +kernel

def g23_05 : Group := ⟨(85, 15, 3, 1), [
  (85, 15, 3)
]⟩
theorem g23_05_valid : groupValid g23_05 = true := by decide +kernel

def g23_06 : Group := ⟨(85, 33, 1, 1), [
  (85, 33, 1)
]⟩
theorem g23_06_valid : groupValid g23_06 = true := by decide +kernel

def g23_07 : Group := ⟨(86, 10, 5, 1), [
  (86, 10, 5)
]⟩
theorem g23_07_valid : groupValid g23_07 = true := by decide +kernel

def g23_08 : Group := ⟨(86, 12, 4, 1), [
  (86, 12, 4)
]⟩
theorem g23_08_valid : groupValid g23_08 = true := by decide +kernel

def g23_09 : Group := ⟨(86, 20, 2, 1), [
  (86, 20, 2)
]⟩
theorem g23_09_valid : groupValid g23_09 = true := by decide +kernel

def g23_10 : Group := ⟨(87, 6, 9, 1), [
  (87, 6, 9)
]⟩
theorem g23_10_valid : groupValid g23_10 = true := by decide +kernel

def g23_11 : Group := ⟨(87, 32, 1, 1), [
  (87, 32, 1)
]⟩
theorem g23_11_valid : groupValid g23_11 = true := by decide +kernel

def chunk23 : List Group := [g23_00, g23_01, g23_02, g23_03, g23_04, g23_05, g23_06, g23_07, g23_08, g23_09, g23_10, g23_11]
theorem chunk23_valid : (chunk23).all groupValid = true := by
  simp only [chunk23, List.all_cons, List.all_nil, g23_00_valid, g23_01_valid, g23_02_valid, g23_03_valid, g23_04_valid, g23_05_valid, g23_06_valid, g23_07_valid, g23_08_valid, g23_09_valid, g23_10_valid, g23_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
