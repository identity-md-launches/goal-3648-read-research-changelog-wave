import FloorStudy.ForsRiskBounds.Expansion

namespace FloorStudy.ForsRiskBounds
open Finset
open _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e
open PorsMonotone ForsRisk

/-- Nonnegative numerator, equal to Python's `denom-aj+(leaves-1)^j`. -/
def numerator (h a j : ℕ) : ℕ := (2^h-1)*(2^a)^j+(2^a-1)^j

def denominator (h a j : ℕ) : ℕ := 2^h*(2^a)^j

theorem denominator_pos (h a j : ℕ) : 0<denominator h a j := by
  unfold denominator
  positivity

/-- Correspondence to the base of each binomial generating-function term. -/
theorem base_ratio (h a j : ℕ) :
    (numerator h a j:ℚ)/denominator h a j =
      1-1/(2:ℚ)^h + 1/(2:ℚ)^h * miss (2^a)^j := by
  have hm : miss (2^a) = ((2:ℚ)^a-1)/(2:ℚ)^a := by
    unfold miss
    push_cast
    field_simp
  rw [hm]
  simp only [numerator, denominator, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub Nat.one_le_two_pow, Nat.cast_one, Nat.cast_ofNat, div_pow]
  field_simp

/-- Unclipped alternating lower numerator (scale s). -/
def alternatingLo (s p h k a : ℕ) : ℚ :=
  ∑ j ∈ range (k-1+1), coefficient (k-1) j *
    (if Even j then (powerLo s (numerator h a j) (denominator h a j) p:ℚ)
     else (powerHi s (numerator h a j) (denominator h a j) p:ℚ))

def alternatingHi (s p h k a : ℕ) : ℚ :=
  ∑ j ∈ range (k-1+1), coefficient (k-1) j *
    (if Even j then (powerHi s (numerator h a j) (denominator h a j) p:ℚ)
     else (powerLo s (numerator h a j) (denominator h a j) p:ℚ))

theorem alternatingLo_sound {s : ℕ} (hs : 0<s) (p h k a : ℕ) :
    alternatingLo s p h k a ≤ (s:ℚ)*exactRisk (2^p) h k a := by
  rw [risk_expansion, mul_sum]
  unfold alternatingLo
  apply sum_le_sum
  intro j _
  have hl := powerLo_sound (num:=numerator h a j) hs (denominator_pos h a j) p
  have hu := powerHi_sound (num:=numerator h a j) hs (denominator_pos h a j) p
  rw [base_ratio] at hl hu
  have hc : (0:ℚ) ≤ (k-1).choose j := by positivity
  unfold coefficient
  rw [neg_one_pow_eq_ite]
  split_ifs with he
  · simp only [one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hl hc]
  · simp only [neg_one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hu hc]

theorem alternatingHi_sound {s : ℕ} (hs : 0<s) (p h k a : ℕ) :
    (s:ℚ)*exactRisk (2^p) h k a ≤ alternatingHi s p h k a := by
  rw [risk_expansion, mul_sum]
  unfold alternatingHi
  apply sum_le_sum
  intro j _
  have hl := powerLo_sound (num:=numerator h a j) hs (denominator_pos h a j) p
  have hu := powerHi_sound (num:=numerator h a j) hs (denominator_pos h a j) p
  rw [base_ratio] at hl hu
  have hc : (0:ℚ) ≤ (k-1).choose j := by positivity
  unfold coefficient
  rw [neg_one_pow_eq_ite]
  split_ifs with he
  · simp only [one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hu hc]
  · simp only [neg_one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hl hc]

theorem risk_le_one (q h k a : ℕ) : exactRisk q h k a ≤ 1 := by
  have hp : (1:ℚ)/(2:ℚ)^h ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  have hav := average_pow q (1/(2:ℚ)^h) 1
  simp only [one_pow, mul_one, sub_add_cancel, one_pow] at hav
  rw [← hav]
  apply pointwise (by positivity) hp
  intro r
  have hh : hit (2^a) r ≤ 1 := by
    unfold hit miss
    have : (0:ℚ) ≤ 1-1/(2:ℚ)^a := by
      rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
      exact one_le_pow₀ (by norm_num)
    push_cast
    exact sub_le_self _ (pow_nonneg this _)
  simpa using pow_le_one₀ (hit_nonneg a r) hh (n:=k-1)

/-- Lower scaled endpoint. k=1 removes r=0, exactly as `risk_interval` does.
For k>=2 this is `max(0,alternatingLo)`. No unconstrained risk input is accepted. -/
def lower (s p h k a : ℕ) : ℚ :=
  max 0 (if k≤1 then (s:ℚ)-powerHi s (2^h-1) (2^h) p
    else alternatingLo s p h k a)

/-- Upper scaled endpoint, including the m=0 correction and clipping to s. -/
def upper (s p h k a : ℕ) : ℚ :=
  min (s:ℚ) (if k≤1 then (s:ℚ)-powerLo s (2^h-1) (2^h) p
    else alternatingHi s p h k a)

theorem zero_base (h : ℕ) : ((2^h-1:ℕ):ℚ)/(2^h:ℕ) = 1-1/(2:ℚ)^h := by
  simp only [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  field_simp

/-- Both endpoints enclose the exact r>=1 expectation, including k=1. -/
theorem effective_interval {s : ℕ} (hs : 0<s) (p h k a : ℕ) (hk : 0<k) :
    lower s p h k a ≤ (s:ℚ)*effectiveRisk (2^p) h k a ∧
    (s:ℚ)*effectiveRisk (2^p) h k a ≤ upper s p h k a := by
  have hn := mul_nonneg (Nat.cast_nonneg s) (effective_nonneg (2^p) h k a)
  have h1 : (s:ℚ)*effectiveRisk (2^p) h k a ≤ s := by
    have := (effective_le_exact (2^p) h k a).trans (risk_le_one (2^p) h k a)
    nlinarith [Nat.cast_nonneg (α:=ℚ) s]
  unfold lower upper
  by_cases hsmall : k≤1
  · have ek : k=1 := by omega
    subst k
    rw [effective_one] at hn h1
    simp only [le_refl, ite_true, effective_one]
    have hl := powerLo_sound (num:=2^h-1) (den:=2^h) hs (by positivity) p
    have hu := powerHi_sound (num:=2^h-1) (den:=2^h) hs (by positivity) p
    rw [zero_base] at hl hu
    constructor
    · exact max_le hn (by nlinarith)
    · exact le_min h1 (by nlinarith)
  · rw [ite_eq_right hsmall, ite_eq_right hsmall, effective_eq_exact (by omega : 2≤k)]
    exact ⟨max_le (mul_nonneg (by positivity) (risk_nonneg ..))
        (alternatingLo_sound hs p h k a),
      le_min (by simpa [effective_eq_exact (by omega : 2≤k)] using h1)
        (alternatingHi_sound hs p h k a)⟩

/-- Sound lower bound on the exact risk used by Model.lean, also valid at k=1. -/
theorem lower_sound {s : ℕ} (hs : 0<s) (p h k a : ℕ) (hk : 0<k) :
    lower s p h k a ≤ (s:ℚ)*exactRisk (2^p) h k a :=
  (effective_interval hs p h k a hk).1.trans
    (mul_le_mul_of_nonneg_left (effective_le_exact ..) (by positivity))

/-- A secure upper bound on Model.lean's risk requires k>=2: at k=1 the prior
risk is 1, whereas Python's r>=1 expectation omits the zero contribution. -/
theorem upper_sound {s : ℕ} (hs : 0<s) (p h k a : ℕ) (hk : 2≤k) :
    (s:ℚ)*exactRisk (2^p) h k a ≤ upper s p h k a := by
  simpa [effective_eq_exact hk] using (effective_interval hs p h k a (by omega)).2

end FloorStudy.ForsRiskBounds
