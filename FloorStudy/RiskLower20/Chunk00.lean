import FloorStudy.RiskLower20.Groups

namespace FloorStudy.RiskLower20
set_option maxRecDepth 8192
set_option maxHeartbeats 0

def g00_00 : Group := ⟨(12, 12, 18, 225), [
  (12, 12, 18)
]⟩
theorem g00_00_valid : groupValid g00_00 = true := by decide +kernel

def g00_01 : Group := ⟨(12, 14, 17, 256), [
  (8, 14, 17), (12, 13, 17)
]⟩
theorem g00_01_valid : groupValid g00_01 = true := by decide +kernel

def g00_02 : Group := ⟨(12, 15, 16, 228), [
  (4, 15, 16)
]⟩
theorem g00_02_valid : groupValid g00_02 = true := by decide +kernel

def g00_03 : Group := ⟨(13, 11, 18, 111), [
  (13, 11, 18)
]⟩
theorem g00_03_valid : groupValid g00_03 = true := by decide +kernel

def g00_04 : Group := ⟨(13, 12, 17, 109), [
  (13, 12, 17)
]⟩
theorem g00_04_valid : groupValid g00_04 = true := by decide +kernel

def g00_05 : Group := ⟨(13, 14, 16, 129), [
  (13, 13, 16), (13, 14, 16)
]⟩
theorem g00_05_valid : groupValid g00_05 = true := by decide +kernel

def g00_06 : Group := ⟨(13, 16, 15, 142), [
  (2, 16, 15), (13, 15, 15)
]⟩
theorem g00_06_valid : groupValid g00_06 = true := by decide +kernel

def g00_07 : Group := ⟨(13, 17, 14, 110), [
  (2, 17, 14)
]⟩
theorem g00_07_valid : groupValid g00_07 = true := by decide +kernel

def g00_08 : Group := ⟨(14, 10, 18, 52), [
  (14, 10, 18)
]⟩
theorem g00_08_valid : groupValid g00_08 = true := by decide +kernel

def g00_09 : Group := ⟨(14, 11, 17, 54), [
  (14, 11, 17)
]⟩
theorem g00_09_valid : groupValid g00_09 = true := by decide +kernel

def g00_10 : Group := ⟨(14, 12, 16, 53), [
  (14, 12, 16)
]⟩
theorem g00_10_valid : groupValid g00_10 = true := by decide +kernel

def g00_11 : Group := ⟨(14, 14, 15, 66), [
  (14, 14, 15)
]⟩
theorem g00_11_valid : groupValid g00_11 = true := by decide +kernel

def chunk00 : List Group := [g00_00, g00_01, g00_02, g00_03, g00_04, g00_05, g00_06, g00_07, g00_08, g00_09, g00_10, g00_11]
theorem chunk00_valid : (chunk00).all groupValid = true := by
  simp only [chunk00, List.all_cons, List.all_nil, g00_00_valid, g00_01_valid, g00_02_valid, g00_03_valid, g00_04_valid, g00_05_valid, g00_06_valid, g00_07_valid, g00_08_valid, g00_09_valid, g00_10_valid, g00_11_valid, Bool.true_and]

end FloorStudy.RiskLower20
