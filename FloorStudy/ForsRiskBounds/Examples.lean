import FloorStudy.ForsRiskBounds.Interface

/-! Small exact tests, including the k=1 r=0 regression and equality boundary.
All numerical proofs reduce in Lean's kernel; no native evaluation is trusted. -/
namespace FloorStudy.ForsRiskBounds

/-- Nonexact fixed-point arithmetic genuinely rounds in both directions. -/
theorem nonexact_rounding : powerLo 16 1 3 1 = 1 ∧ powerHi 16 1 3 1 = 3 := by
  decide +kernel

/-- q=1, h=a=1, m=1: one Bernoulli hit followed by a half-probability hit. -/
theorem small_risk : exactRisk 1 1 2 1 = (1:ℚ)/4 := by decide +kernel

theorem small_endpoints : lower 16 0 1 2 1 = 4 ∧ upper 16 0 1 2 1 = 4 := by
  decide +kernel

/-- The prior counts the zero term at k=1; the corrected convention does not. -/
theorem zero_term_regression :
    exactRisk 1 1 1 1 = 1 ∧ effectiveRisk 1 1 1 1 = (1:ℚ)/2 ∧
    lower 16 0 1 1 1 = 8 ∧ upper 16 0 1 1 1 = 8 := by
  decide +kernel

/-- Security accepts exact equality at z=126. -/
theorem equality_secure : Secure 0 1 2 1 126 :=
  upper_secure (s:=16) (by decide) (by decide) (by decide +kernel)

/-- One bit below equality is strictly rejected. -/
theorem below_equality_reject : ¬ Secure 0 1 2 1 125 := by
  apply corner_implication (le_refl 1) (le_refl 2) (le_refl 1) (le_refl 125)
  exact lower_reject (s:=16) (by decide) (by decide) (by decide +kernel)

/-- The lower test is strict: equality cannot be used to reject. -/
theorem equality_not_strict : ¬ ((16:ℚ)*2^126 < lower 16 0 1 2 1 * 2^128) := by
  decide +kernel

/-- Exact nonvacuous least-z boundary, for every candidate exponent t>=1. -/
theorem small_least_z : ∀ t : ℕ, 1≤t → (Secure 0 1 2 1 t ↔ 126≤t) := by
  apply least_secure_z (s:=16) (by decide) (by decide) (by decide)
  · decide +kernel
  · exact Or.inr (by decide +kernel)

/-- First supplied q16 corner, with its literal decoded dyadic numerator. -/
theorem sample_q16_corner :
    CornerCertificate (2^512) 16 1 11 13 22 0xd0e70507bc59f11088c982d7dc1ab59d8ad4b58d67f58aa491c861b1d9a3f53f435c13e44f8d83b92d32ffa90e2b7c0db947e2ac87dcc75375fc8d2ec20a2714 := by
  decide +kernel

/-- The sample record really rejects a point of the exact model predicate. -/
theorem sample_q16_rejection : ¬ Secure 16 1 12 13 22 :=
  corner_certificate sample_q16_corner (by decide) (by decide) (by decide) (by decide) (by decide)

/-- First supplied q20 corner, with its literal decoded dyadic numerator. -/
theorem sample_q20_corner :
    CornerCertificate (2^512) 20 1 10 18 20 0x3bcd7acac5662404ce7dac0fb4d37afb2d305e9eaf8136779f867d449c957a2293b4258b05158abec5af01adf9d52b8e36aecb2d03a5d753e78afbedabebe5db := by
  decide +kernel

/-- The sample record really rejects a point of the exact model predicate. -/
theorem sample_q20_rejection : ¬ Secure 20 1 11 18 20 :=
  corner_certificate sample_q20_corner (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The sample lower numerator agrees exactly with Python's encoded value. -/
theorem sample_q16_endpoint : lower (2^512) 16 1 12 13 = (0xd0e70507bc59f11088c982d7dc1ab59d8ad4b58d67f58aa491c861b1d9a3f53f435c13e44f8d83b92d32ffa90e2b7c0db947e2ac87dcc75375fc8d2ec20a2714:ℕ) := by
  decide +kernel

/-- First q16 terminal, checking both supplied dyadic endpoints. -/
theorem sample_q16_terminal :
    TerminalCertificate (2^512) 16 15 9 16 17 0x15f111fbf37c34aa632c82f7af345802bf8b086b830584482c9691911347e9d7712a5b47fdaac86202bb5f6be8bf7a429bf49 0x15f111fbf37c34aa632c82f7af345802bf8b086b830584482c9691911347e9d7712a5b47fdaac86202bb5f6be8bf7a45dbd1a := by
  decide +kernel

/-- Exact least secure grinding boundary of that terminal shape. -/
theorem sample_q16_least_z : ∀ t : ℕ, 16≤t → (Secure 16 15 9 16 t ↔ 17≤t) :=
  terminal_certificate sample_q16_terminal

/-- The sample lower numerator agrees exactly with Python's encoded value. -/
theorem sample_q20_endpoint : lower (2^512) 20 1 11 18 = (0x3bcd7acac5662404ce7dac0fb4d37afb2d305e9eaf8136779f867d449c957a2293b4258b05158abec5af01adf9d52b8e36aecb2d03a5d753e78afbedabebe5db:ℕ) := by
  decide +kernel

/-- First q20 terminal, checking both supplied dyadic endpoints. -/
theorem sample_q20_terminal :
    TerminalCertificate (2^512) 20 20 8 17 19 0x6d9d10bf9426abfd5e3de15512884d687832e7afb9ba8ae7336ba36ffae7a73793eef4838aa8bd3ebbab75d3e9a3fb8674a66 0x6d9d10bf9426abfd5e3de15512884d687832e7afb9ba8ae7336ba36ffae7a73793eef4838aa8bd3ebbab75d3e9a3fba2f4702 := by
  decide +kernel

/-- Exact least secure grinding boundary of that terminal shape. -/
theorem sample_q20_least_z : ∀ t : ℕ, 17≤t → (Secure 20 20 8 17 t ↔ 19≤t) :=
  terminal_certificate sample_q20_terminal

end FloorStudy.ForsRiskBounds
