import FloorStudy.Model

/-! Upper bounds for the study's clipped occupancy predicate.  The prior model
and its credited proof are imported unchanged. -/
namespace FloorStudy.WitnessRisk
open Finset
open _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsMonotone
open _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsOrder

/-- The binomial factorial moment, proved for the actual rational mass. -/
theorem factorial_moment (q s : ℕ) (p : ℚ) :
    average q p (fun r ↦ (r.choose s : ℚ)) = (q.choose s : ℚ) * p^s := by
  induction q generalizing s with
  | zero =>
    cases s <;> simp [average, mass]
  | succ q ih =>
    cases s with
    | zero =>
      rw [avg_step]
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at *
      have hz := ih 0
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one] at hz
      rw [hz]
      ring
    | succ s =>
      rw [avg_step, ih]
      have shift : average q p (fun r ↦ ((r+1).choose (s+1) : ℚ)) =
          average q p (fun r ↦ (r.choose (s+1) : ℚ)) +
          average q p (fun r ↦ (r.choose s : ℚ)) := by
        simp only [average, Nat.choose_succ_succ, Nat.cast_add, mul_add, sum_add_distrib]
        exact add_comm _ _
      rw [shift, ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

theorem mass_nonneg (q r : ℕ) (p : ℚ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ mass q r p := by
  unfold mass
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

theorem clip_le_one (r k A : ℕ) (hA : 0 < A) : clip r k A ≤ 1 := by
  have den : (0:ℚ) < (A*k).choose k := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_left k hA)
  apply (div_le_one den).mpr
  exact_mod_cast Nat.choose_le_choose k (Nat.mul_le_mul_right k (min_le_right r A))

/-- For indices past R the clipped factor is at most one, and the
    factorial moment bounds the whole omitted tail, with no asymptotics. -/
theorem clipped_head_tail (q k A R : ℕ) (p U : ℚ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hA : 0 < A) (hR : R ≤ q)
    (survival : ∀ r ≤ R, (1-p)^(q-r) ≤ U) :
    average q p (fun r ↦ clip r k A) ≤
      U * (∑ r ∈ range (R+1), (q.choose r : ℚ) * p^r * clip r k A) +
        (q.choose (R+1) : ℚ) * p^(R+1) := by
  let f := fun r ↦ mass q r p * clip r k A
  let g := fun r ↦ mass q r p * (r.choose (R+1) : ℚ)
  have splitf : average q p (fun r ↦ clip r k A) =
      (∑ r ∈ range (R+1), f r) + ∑ i ∈ range (q-R), f (R+1+i) := by
    unfold average
    simpa only [show R+1+(q-R)=q+1 by omega] using
      (sum_range_add f (R+1) (q-R))
  have head : (∑ r ∈ range (R+1), f r) ≤
      U * (∑ r ∈ range (R+1), (q.choose r : ℚ) * p^r * clip r k A) := by
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    have hs := survival r (by have := mem_range.mp hr; omega)
    have hc : 0 ≤ clip r k A := by unfold clip; positivity
    dsimp [f, mass]
    nlinarith [mul_le_mul_of_nonneg_left hs
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg (q.choose r)) (pow_nonneg hp r)) hc)]
  have tail : (∑ i ∈ range (q-R), f (R+1+i)) ≤
      (q.choose (R+1) : ℚ) * p^(R+1) := by
    calc
      _ ≤ ∑ i ∈ range (q-R), g (R+1+i) := by
        apply sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (mass_nonneg _ _ p hp hp1)
        have hc : (1:ℚ) ≤ (R+1+i).choose (R+1) := by
          exact_mod_cast Nat.choose_pos (by omega : R+1 ≤ R+1+i)
        exact (clip_le_one _ _ _ hA).trans hc
      _ ≤ average q p (fun r ↦ (r.choose (R+1) : ℚ)) := by
        have sp := sum_range_add g (R+1) (q-R)
        have nn : 0 ≤ ∑ r ∈ range (R+1), g r := by
          apply sum_nonneg
          intro r _
          exact mul_nonneg (mass_nonneg _ _ p hp hp1) (Nat.cast_nonneg _)
        change _ ≤ ∑ r ∈ range (q+1), g r
        rw [show q+1 = R+1+(q-R) by omega, sp]
        linarith
      _ = _ := factorial_moment q (R+1) p
  rw [splitf]
  exact add_le_add head tail

/-- Positive truncated reciprocal of the survival probability. -/
def inverseHead (n L J : ℕ) : ℚ :=
  ∑ j ∈ range (J+1), (n.choose j : ℚ) / ((L-1 : ℕ) : ℚ)^j

theorem inverseHead_pos (n L J : ℕ) : 0 < inverseHead n L J := by
  unfold inverseHead
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, div_one]
  have nn : 0 ≤ ∑ j ∈ range J, (n.choose (j+1) : ℚ) / ((L-1 : ℕ) : ℚ)^(j+1) := by
    apply sum_nonneg; intro j _; positivity
  linarith

theorem survival_bound (q L R J : ℕ) (hL : 1 < L) (hR : R ≤ q)
    (hJ : J ≤ q-R) :
    ∀ r ≤ R, (1 - 1/(L:ℚ))^(q-r) ≤ 1 / inverseHead (q-R) L J := by
  have hl : (0:ℚ) < L := by exact_mod_cast (by omega : 0<L)
  have hm : (0:ℚ) < ((L-1:ℕ):ℚ) := by exact_mod_cast (by omega : 0<L-1)
  have hid : (1 - 1/(L:ℚ)) * (1 + 1/((L-1:ℕ):ℚ)) = 1 := by
    rw [Nat.cast_sub (by omega : 1≤L), Nat.cast_one]
    have hm' : (L:ℚ)-1 ≠ 0 := by
      have : (1:ℚ) < L := by exact_mod_cast hL
      linarith
    field_simp [hm']
    ring
  have low : inverseHead (q-R) L J ≤ (1 + 1/((L-1:ℕ):ℚ))^(q-R) := by
    rw [add_comm (1:ℚ), add_pow]
    simp only [one_pow, mul_one, one_div_pow]
    unfold inverseHead
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega : J+1 ≤ q-R+1)) (by intro i _ _; positivity))
    apply sum_le_sum
    intro i _
    simp [div_eq_mul_inv, mul_comm]
  have hs : 0 ≤ 1 - 1/(L:ℚ) := by
    apply sub_nonneg.mpr
    apply (div_le_one hl).mpr
    exact_mod_cast (by omega : 1≤L)
  have hs1 : 1 - 1/(L:ℚ) ≤ 1 := by linarith [one_div_nonneg.mpr hl.le]
  have prod : (1 - 1/(L:ℚ))^(q-R) * inverseHead (q-R) L J ≤ 1 := by
    calc
      _ ≤ (1 - 1/(L:ℚ))^(q-R) * (1 + 1/((L-1:ℕ):ℚ))^(q-R) :=
        mul_le_mul_of_nonneg_left low (pow_nonneg hs _)
      _ = 1 := by rw [← mul_pow, hid, one_pow]
  have bound := (le_div_iff₀ (inverseHead_pos (q-R) L J)).mpr prod
  intro r hr
  exact (pow_le_pow_of_le_one hs hs1 (by omega : q-R ≤ q-r)).trans bound

/-- Integer numerator of the exact clipped head, with common denominator
    `L^R * choose (A*k) k`. No unclipped approximation is substituted. -/
def headNumerator (q L k A R : ℕ) : ℕ :=
  ∑ r ∈ range (R+1), q.choose r * L^(R-r) * ((min r A)*k).choose k

theorem head_eq (q L k A R : ℕ) (hL : 0 < L) (hA : 0 < A) :
    (∑ r ∈ range (R+1), (q.choose r : ℚ) * (1/(L:ℚ))^r * clip r k A) =
      (headNumerator q L k A R : ℚ) / ((L:ℚ)^R * ((A*k).choose k : ℚ)) := by
  have hl : (L:ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  have hd : ((A*k).choose k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_mul_of_pos_left k hA)).ne'
  unfold headNumerator
  rw [Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro r hr
  have he : (L:ℚ)^R = (L:ℚ)^r * (L:ℚ)^(R-r) := by
    rw [← pow_add, Nat.add_sub_of_le (by have := mem_range.mp hr; omega : r≤R)]
  simp only [clip, Nat.cast_mul, Nat.cast_pow, one_div_pow, he]
  field_simp

/-- The exact model, bounded by the integer head certificate and a proved
    one-sided factorial-moment tail. -/
theorem expectation_upper (p h k a R J : ℕ)
    (hh : 0 < h) (hR : R ≤ 2^p) (hJ : J ≤ 2^p-R) :
    expectation p h k a ≤
      (headNumerator (2^p) (2^h) k (2^a) R : ℚ) /
        (inverseHead (2^p-R) (2^h) J * (2:ℚ)^(h*R) *
          (((2^a)*k).choose k : ℚ)) +
      ((2^p).choose (R+1) : ℚ) / (2:ℚ)^(h*(R+1)) := by
  have hL : 1 < 2^h := Nat.one_lt_pow (by omega) (by decide)
  have surv := survival_bound (2^p) (2^h) R J hL hR hJ
  have hp1 : 1/(2:ℚ)^h ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact one_le_pow₀ (by norm_num)
  rw [normalized]
  have bound := clipped_head_tail (2^p) k (2^a) R (1/(2:ℚ)^h)
    (1/inverseHead (2^p-R) (2^h) J) (by positivity) hp1 (by positivity) hR
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using surv)
  have he := head_eq (2^p) (2^h) k (2^a) R (by positivity) (by positivity)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at he
  rw [he] at bound
  simp only [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, one_div_pow] at bound
  convert bound using 1 <;> ring

end FloorStudy.WitnessRisk
