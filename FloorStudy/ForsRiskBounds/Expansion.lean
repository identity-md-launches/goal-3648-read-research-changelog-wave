import FloorStudy.ForsRiskBounds.Arithmetic

set_option maxRecDepth 2048

namespace FloorStudy.ForsRiskBounds
open Finset
open _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e
open PorsMonotone ForsRisk

/-- The exact risk appearing in `FloorStudy.ForsAdmissible`, not a new symbol. -/
abbrev exactRisk := ForsRisk.risk

/-- Binomial averages commute with finite linear combinations. -/
theorem average_sum (q : ℕ) (p : ℚ) (s : Finset ℕ) (f : ℕ → ℕ → ℚ) :
    average q p (fun r => ∑ j ∈ s, f j r) = ∑ j ∈ s, average q p (f j) := by
  simp only [average, mul_sum]
  rw [sum_comm]

theorem average_mul (q : ℕ) (p c : ℚ) (f : ℕ → ℚ) :
    average q p (fun r => c*f r) = c*average q p f := by
  simp only [average, mul_sum]
  apply sum_congr rfl
  intro r _
  ring

/-- Exact binomial probability generating function, proved without expanding q terms. -/
theorem average_pow (q : ℕ) (p x : ℚ) :
    average q p (fun r => x^r) = (1-p+p*x)^q := by
  induction q with
  | zero => simp [average, mass]
  | succ q ih =>
    rw [avg_step]
    have hs : average q p (fun r => x^(r+1)) = x*average q p (fun r => x^r) := by
      simpa [pow_succ, mul_comm] using average_mul q p x (fun r => x^r)
    rw [hs, ih, pow_succ]
    ring

/-- Coefficient of the j-th alternating term. -/
def coefficient (m j : ℕ) : ℚ := (-1:ℚ)^j * m.choose j

/-- The finite (m+1)-term identity used by model.py; q is arbitrary. -/
theorem risk_expansion (q h k a : ℕ) :
    exactRisk q h k a = ∑ j ∈ range (k-1+1), coefficient (k-1) j *
      (1-1/(2:ℚ)^h + 1/(2:ℚ)^h * (miss (2^a))^j)^q := by
  have expand (r : ℕ) : hit (2^a) r ^ (k-1) =
      ∑ j ∈ range (k-1+1), coefficient (k-1) j * ((miss (2^a))^j)^r := by
    unfold hit
    rw [show 1 - miss (2^a)^r = -(miss (2^a)^r)+1 by ring, add_pow]
    apply sum_congr rfl
    intro j _
    rw [neg_pow]
    simp only [one_pow, mul_one, coefficient]
    rw [← pow_mul, Nat.mul_comm r j, pow_mul]
    ring
  unfold exactRisk ForsRisk.risk
  simp_rw [expand]
  rw [average_sum]
  apply sum_congr rfl
  intro j _
  rw [average_mul, average_pow]

/-- Remove r=0 also when m=0; Python's effective risk convention. -/
def effectiveRisk (q h k a : ℕ) : ℚ :=
  average q (1/(2:ℚ)^h) (fun r => if r=0 then 0 else hit (2^a) r ^ (k-1))

theorem mass_nonneg (q h r : ℕ) : 0 ≤ mass q r (1/(2:ℚ)^h) := by
  have hp : (1:ℚ)/(2:ℚ)^h ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  unfold mass
  positivity

theorem hit_nonneg (a r : ℕ) : 0 ≤ hit (2^a) r := by
  have hm : 0 ≤ miss (2^a) := by
    unfold miss
    rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.one_le_two_pow
  have hm' : miss (2^a) ≤ 1 := sub_le_self _ (by positivity)
  exact sub_nonneg.mpr (pow_le_one₀ hm hm')

theorem risk_nonneg (q h k a : ℕ) : 0 ≤ exactRisk q h k a := by
  unfold exactRisk ForsRisk.risk average
  exact sum_nonneg fun r _ => mul_nonneg (mass_nonneg q h r) (pow_nonneg (hit_nonneg a r) _)

theorem effective_nonneg (q h k a : ℕ) : 0 ≤ effectiveRisk q h k a := by
  unfold effectiveRisk average
  apply sum_nonneg
  intro r _
  dsimp only
  split_ifs
  · simp
  · exact mul_nonneg (mass_nonneg q h r) (pow_nonneg (hit_nonneg a r) _)

theorem effective_le_exact (q h k a : ℕ) : effectiveRisk q h k a ≤ exactRisk q h k a := by
  unfold effectiveRisk exactRisk ForsRisk.risk average
  apply sum_le_sum
  intro r _
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg q h r)
  dsimp only
  split_ifs
  · exact pow_nonneg (hit_nonneg a r) _
  · exact le_rfl

theorem effective_eq_exact {q h k a : ℕ} (hk : 2≤k) :
    effectiveRisk q h k a = exactRisk q h k a := by
  unfold effectiveRisk exactRisk ForsRisk.risk average
  apply sum_congr rfl
  intro r _
  by_cases hr : r=0
  · subst r
    simp [hit, show k-1≠0 by omega]
  · simp [hr]

/-- Explicitly displays the omitted r=0 contribution in the k=1 case. -/
theorem effective_one (q h a : ℕ) :
    effectiveRisk q h 1 a = 1-(1-1/(2:ℚ)^h)^q := by
  have hp := average_pow q (1/(2:ℚ)^h) 1
  simp only [one_pow, mul_one, sub_add_cancel, one_pow] at hp
  have hs : average q (1/(2:ℚ)^h) (fun r => if r=0 then (1:ℚ) else 0) =
      (1-1/(2:ℚ)^h)^q := by
    unfold average
    rw [sum_eq_single 0]
    · simp [mass]
    · intro b _ hb
      simp [hb]
    · simp
  unfold effectiveRisk average
  have hd : (∑ r ∈ range (q+1), mass q r (1/(2:ℚ)^h) * (if r=0 then (0:ℚ) else 1)) =
      average q (1/(2:ℚ)^h) (fun _ => 1) -
      average q (1/(2:ℚ)^h) (fun r => if r=0 then 1 else 0) := by
    simp only [average, ← sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    split_ifs <;> ring
  simpa only [Nat.sub_self, pow_zero, one_div] using hd.trans (by rw [hp, hs]; simp only [one_div])

/-- Nonnegative partial sums are lower enclosures; r=0 is never silently included. -/
theorem partial_sum_le (q h k a : ℕ) (rs : Finset ℕ)
    (hr : ∀ r ∈ rs, r≤q) :
    (∑ r ∈ rs, mass q r (1/(2:ℚ)^h) *
      (if r=0 then 0 else hit (2^a) r ^ (k-1))) ≤ effectiveRisk q h k a := by
  unfold effectiveRisk average
  apply sum_le_sum_of_subset_of_nonneg
  · intro r hmem
    exact mem_range.mpr (Nat.lt_succ_of_le (hr r hmem))
  · intro r _ _
    split_ifs
    · simp
    · exact mul_nonneg (mass_nonneg q h r) (pow_nonneg (hit_nonneg a r) _)

/-- Rounded nonnegative per-r enclosures can be summed over any supported subset.
The premise names the exact binomial term, rather than an arbitrary risk oracle. -/
theorem rounded_partial_sum_le {s q h k a : ℕ} (rs : Finset ℕ)
    (hr : ∀ r ∈ rs, r≤q) (terms : ℕ → ℕ)
    (ht : ∀ r ∈ rs, (terms r:ℚ) ≤ (s:ℚ)*
      (mass q r (1/(2:ℚ)^h) * (if r=0 then 0 else hit (2^a) r ^ (k-1)))) :
    ((∑ r ∈ rs, terms r:ℕ):ℚ) ≤ (s:ℚ)*effectiveRisk q h k a := by
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ r ∈ rs, (s:ℚ)*(mass q r (1/(2:ℚ)^h) *
        (if r=0 then 0 else hit (2^a) r ^ (k-1))) := sum_le_sum ht
    _ = (s:ℚ)*(∑ r ∈ rs, mass q r (1/(2:ℚ)^h) *
        (if r=0 then 0 else hit (2^a) r ^ (k-1))) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (partial_sum_le q h k a rs hr) (by positivity)

/-- For q>=1, the corrected k=1 expectation is at least the one-query risk.
This supplies replay.py's coarse k=1 rejection independently of the zero term. -/
theorem effective_one_lower {q : ℕ} (hq : 1≤q) (h a : ℕ) :
    1/(2:ℚ)^h ≤ effectiveRisk q h 1 a := by
  rw [effective_one]
  have hp : (1:ℚ)/(2:ℚ)^h ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  have ht := pow_le_pow_of_le_one (sub_nonneg.mpr hp)
    (sub_le_self 1 (by positivity : (0:ℚ)≤1/(2:ℚ)^h)) hq
  simp only [pow_one] at ht
  linarith

end FloorStudy.ForsRiskBounds
