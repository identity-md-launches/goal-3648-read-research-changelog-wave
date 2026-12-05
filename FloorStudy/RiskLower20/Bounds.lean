import FloorStudy.Model

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024

namespace FloorStudy.RiskLower20
open Finset
open _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa
open PorsMonotone
open _root_.B_9eaa4ade9ffecbe4d5a9fa3285f179bc05eaa161c6a5286387e5f0d5e0488e3c.PorsEndpoints (bits exp_bits)
open _root_.B_9eaa4ade9ffecbe4d5a9fa3285f179bc05eaa161c6a5286387e5f0d5e0488e3c.PorsLower (powLower pow_lower exponent)

/-- Scale 2^1024 of the dyadic lower bound on (1-2^-h)^(2^20). -/
def scale : ℕ := 2^1024
def q : ℕ := 2^20

/-- A floor-rounded dyadic lower bound on the probability of no hits. -/
def qlow (h : ℕ) : ℕ :=
  powLower scale (scale*(2^h-1)/2^h) (bits 20)

def squares (S x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => let y := squares S x n; y*y/S

private theorem initial_eq (h : ℕ) (hh : h ≤ 1024) :
    scale*(2^h-1)/2^h = scale - 2^(1024-h) := by
  have eq : 1024-h+h=1024 := by omega
  have hs : scale = 2^(1024-h)*2^h := by rw [scale, ← pow_add, eq]
  have hp : 0 < (2:ℕ)^h := by positivity
  rw [hs, Nat.mul_right_comm]
  rw [Nat.mul_div_cancel _ hp]
  rw [Nat.mul_sub_left_distrib, mul_one]

private theorem powLower_bits_eq (S x : ℕ) (hS : 0<S) (n : ℕ) :
    powLower S x (bits n) = squares S x n := by
  induction n with
  | zero => simp only [bits, powLower, squares, ite_true]
            rw [Nat.mul_div_cancel_left _ hS, Nat.mul_div_cancel_left _ hS]
  | succ n ih => simp only [bits, powLower, Bool.false_eq_true, ite_false, ih, squares]

theorem qlow_eq (h : ℕ) (hh : h ≤ 1024) :
    qlow h = squares (2^1024) (2^1024 - 2^(1024-h)) 20 := by
  rw [qlow, initial_eq h hh, powLower_bits_eq _ _ (show 0<scale by decide)]
  rfl


/-- Directed rounding, verified using the prior integer power lemma. -/
theorem power_bound (h : ℕ) :
    (qlow h : ℚ) / scale ≤ (1-1/(2:ℚ)^h)^q := by
  have hh : 0 < (2:ℕ)^h := by positivity
  have hb := pow_lower (S:=scale) (H:=2^h) (num:=2^h-1)
    (a:=scale*(2^h-1)/2^h) (by decide) (Nat.div_mul_le_self ..) (bits 20)
  rw [exp_bits] at hb
  change qlow h * (2^h)^q ≤ scale*(2^h-1)^q at hb
  have hc : (qlow h : ℚ)*((2:ℚ)^h)^q ≤ (scale:ℚ)*((2:ℚ)^h-1)^q := by
    have hc' := (Nat.cast_le (α:=ℚ)).2 hb
    push_cast [Nat.cast_sub (show 1 ≤ (2:ℕ)^h by omega)] at hc'
    exact hc'
  rw [show (1-1/(2:ℚ)^h) = ((2:ℚ)^h-1)/(2:ℚ)^h by field_simp, div_pow]
  exact (div_le_div_iff₀ (by norm_num [scale]) (by positivity)).2 (by simpa only [mul_comm] using hc)

def fast (n k : ℕ) : ℕ := n.descFactorial k / k.factorial
theorem fast_eq (n k : ℕ) : fast n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial ..).symm

/-- Horner evaluation of the nonnegative clipped binomial head, r = 1..R. -/
def numerator (h k a : ℕ) : ℕ → ℕ
  | 0 => 0
  | R+1 => numerator h k a R * 2^h + fast q (R+1) * fast (min (R+1) (2^a)*k) k

def valid (h k a R : ℕ) : Bool :=
  decide (R ≤ q ∧ fast (2^a*k) k * 2^(1024+h*R) < qlow h * numerator h k a R * 2^128)

theorem numerator_eq (h k a R : ℕ) :
    (numerator h k a R : ℚ) / (2:ℚ)^(h*R) =
    ∑ r ∈ range R, ((q.choose (r+1) : ℚ) * (1/(2:ℚ)^h)^(r+1) *
      ((min (r+1) (2^a)*k).choose k : ℚ)) := by
  induction R with
  | zero => simp only [numerator, Nat.cast_zero, zero_div, sum_range_zero]
  | succ R ih =>
    rw [sum_range_succ, ← ih, numerator, fast_eq, fast_eq]
    push_cast
    rw [Nat.mul_succ, pow_add, one_div_pow, ← pow_mul, Nat.mul_succ, pow_add]
    generalize (q.choose (R+1) : ℚ) = C
    generalize ((min (R+1) (2^a)*k).choose k : ℚ) = M
    field_simp

/-- Strict integer comparison implies a strict violation of the study predicate. -/
theorem rejection {h k a R : ℕ} (hv : valid h k a R = true) :
    1/(2:ℚ)^128 < PorsOrder.expectation 20 h k a := by
  simp only [valid, decide_eq_true_iff, fast_eq] at hv
  obtain ⟨hr, hc⟩ := hv
  let D : ℚ := ((2^a*k : ℕ).choose k : ℚ)
  let prob : ℚ := 1/(2:ℚ)^h
  have hd : 0 < D := by
    dsimp [D]
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_left k (by positivity))
  have hp : 0 ≤ prob := by dsimp [prob]; positivity
  have hp1 : prob ≤ 1 := by
    dsimp [prob]
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have hb : 0 ≤ 1-prob := sub_nonneg.mpr hp1
  have hcQ : D*(2:ℚ)^(1024+h*R) < (qlow h : ℚ)*numerator h k a R*(2:ℚ)^128 := by
    dsimp [D]
    exact_mod_cast hc
  have strict : 1/(2:ℚ)^128 <
      ((qlow h : ℚ)/scale) * ((numerator h k a R : ℚ)/(2:ℚ)^(h*R)) / D := by
    rw [div_mul_div_comm, div_div]
    apply (div_lt_div_iff₀ (by positivity) (show 0 < (scale:ℚ)*(2:ℚ)^(h*R)*D by
      exact mul_pos (mul_pos (by norm_num [scale]) (by positivity)) hd)).2
    change 1*((2:ℚ)^1024*2^(h*R)*D) < _ 
    rw [one_mul, ← pow_add]
    simpa only [mul_comm] using hcQ
  apply strict.trans_le
  rw [numerator_eq, PorsOrder.normalized]
  unfold average
  rw [mul_sum, sum_div]
  calc
    _ ≤ ∑ r ∈ range R, mass q (r+1) prob * PorsOrder.clip (r+1) k (2^a) := by
      apply sum_le_sum
      intro r _
      unfold mass PorsOrder.clip
      change (qlow h : ℚ)/scale * ((q.choose (r+1) : ℚ)*prob^(r+1)*_) / D ≤ _
      have powle : (qlow h : ℚ)/scale ≤ (1-prob)^(q-(r+1)) :=
        (power_bound h).trans (pow_le_pow_of_le_one hb (by linarith) (Nat.sub_le ..))
      have nonneg : 0 ≤ (q.choose (r+1) : ℚ)*prob^(r+1)*((min (r+1) (2^a)*k).choose k : ℚ) := by positivity
      have hh := mul_le_mul_of_nonneg_right powle nonneg
      rw [← mul_div_assoc]
      apply (div_le_div_iff_of_pos_right hd).2
      nlinarith
    _ ≤ _ := by
      rw [sum_range_succ']
      have hsum : ∑ r ∈ range R, mass q (r+1) prob * PorsOrder.clip (r+1) k (2^a) ≤
          ∑ r ∈ range q, mass q (r+1) prob * PorsOrder.clip (r+1) k (2^a) := by
        apply sum_le_sum_of_subset_of_nonneg (range_mono hr)
        intro r _ _
        unfold mass PorsOrder.clip
        positivity
      have hz : 0 ≤ mass q 0 prob * PorsOrder.clip 0 k (2^a) := by
        unfold mass PorsOrder.clip
        positivity
      exact hsum.trans (le_add_of_nonneg_right hz)

theorem reject_height {h H k a R : ℕ} (hk : 0<k) (hh : h≤H)
    (hv : valid H k a R = true) : 1/(2:ℚ)^128 < PorsOrder.expectation 20 h k a :=
  (rejection hv).trans_le (PorsOrder.risk_antitone 20 h H k k a a hk hh le_rfl le_rfl)

end FloorStudy.RiskLower20
