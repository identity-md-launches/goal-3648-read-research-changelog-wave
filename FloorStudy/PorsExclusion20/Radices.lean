import FloorStudy.PorsExclusion20.Reasons

namespace FloorStudy.PorsExclusion20

set_option maxRecDepth 100000

/-- Least full-word radix for each length 19 through 226, inclusive. -/
def radixTable : List ℕ := [
107, 85, 69, 57, 48, 41, 35, 31, 27, 24, 22, 20, 18, 16, 15, 14, 13, 12, 12, 11, 10, 10, 9, 9, 8, 8, 8, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2
]

def minRadix (l : ℕ) : ℕ := (radixTable[l - 19]?).getD 2

private theorem radixTable_checked :
    (List.range' 19 208).all (fun l =>
      decide ((minRadix l - 1)^l < 2^128 ∧ 2^128 ≤ (minRadix l)^l)) = true := by
  decide +kernel

theorem minRadix_bounds {l : ℕ} (hl : 19 ≤ l) (hL : l ≤ 226) :
    (minRadix l - 1)^l < 2^128 ∧ 2^128 ≤ (minRadix l)^l := by
  have hm : l ∈ List.range' 19 208 := List.mem_range'_1.mpr ⟨hl, by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp radixTable_checked l hm)

theorem minRadix_le {w l : ℕ} (hl : 19 ≤ l) (hL : l ≤ 226)
    (hc : 2^128 ≤ w^l) : minRadix l ≤ w := by
  by_contra hn
  have hw : w ≤ minRadix l - 1 := by omega
  have hpow := Nat.pow_le_pow_left hw l
  have hp := (minRadix_bounds hl hL).1
  omega

end FloorStudy.PorsExclusion20
