import FloorStudy.WitnessRisk.Arithmetic

/-! Security bounds for the two gas witnesses. These statements characterize
    the study's predicate; they are not a full security reduction. -/
namespace FloorStudy.WitnessRisk
open _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsOrder
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000

/-- The actual ℚ-valued clipped occupancy risk for (p,h,k,a)=(16,14,9,17),
    with head endpoint 96 and survival truncation degree 8. -/
theorem risk16 : expectation 16 14 9 17 ≤ 1/(2:ℚ)^128 := by
  have bound := expectation_upper 16 14 9 17 96 8
    (by decide) (by decide) (by decide)
  rw [head16_checked, subsets16_checked, tail16_checked, inverse16_checked] at bound
  have evaluated :
      (head16:ℚ) /
          ((10213393824498725787332172667819231:ℚ) /
            192213411069149269263203619428883 *
            (2:ℚ)^(14*96) * (subsets16:ℚ)) +
        (tail16:ℚ)/(2:ℚ)^(14*(96+1)) =
      (upperNum16:ℚ)/(upperDen16:ℚ) := by
    norm_num [head16, subsets16, tail16, upperNum16, upperDen16]
  rw [evaluated] at bound
  apply bound.trans
  have hd : (0:ℚ) < upperDen16 := by exact_mod_cast denominators16_pos.2
  apply (div_le_div_iff₀ hd (by positivity : (0:ℚ)<2^128)).mpr
  simpa only [one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (show (upperNum16:ℚ) * (2:ℚ)^128 ≤ (upperDen16:ℚ) by exact_mod_cast comparison16)

/-- The actual ℚ-valued clipped occupancy risk for (p,h,k,a)=(20,26,9,14),
    with head endpoint 32 and survival truncation degree 0. -/
theorem risk20 : expectation 20 26 9 14 ≤ 1/(2:ℚ)^128 := by
  have bound := expectation_upper 20 26 9 14 32 0
    (by decide) (by decide) (by decide)
  rw [head20_checked, subsets20_checked, tail20_checked, inverse20_checked] at bound
  have evaluated :
      (head20:ℚ) /
          ((1:ℚ) /
            1 *
            (2:ℚ)^(26*32) * (subsets20:ℚ)) +
        (tail20:ℚ)/(2:ℚ)^(26*(32+1)) =
      (upperNum20:ℚ)/(upperDen20:ℚ) := by
    norm_num [head20, subsets20, tail20, upperNum20, upperDen20]
  rw [evaluated] at bound
  apply bound.trans
  have hd : (0:ℚ) < upperDen20 := by exact_mod_cast denominators20_pos.2
  apply (div_le_div_iff₀ hd (by positivity : (0:ℚ)<2^128)).mpr
  simpa only [one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (show (upperNum20:ℚ) * (2:ℚ)^128 ≤ (upperDen20:ℚ) by exact_mod_cast comparison20)

end FloorStudy.WitnessRisk
