import FloorStudy.Prior

/-!
Directed nonnegative fixed-point arithmetic for the FORS certificates.
Credit: the exact binomial risk and prior lower-mass certificates are due to
Hrishikesh Huilgolkar; this module adds the interval interface.
-/
namespace FloorStudy.ForsRiskBounds

/-- Ceiling division, with positive denominator required by soundness. -/
def ceilDiv (n s : ℕ) : ℕ := (n+s-1)/s

/-- Repeated rounded-down squaring, representing exponent `2^t`. -/
def downSq (s x : ℕ) : ℕ → ℕ
  | 0 => x
  | t+1 => let y := downSq s x t; y*y/s

/-- Repeated rounded-up squaring, representing exponent `2^t`. -/
def upSq (s x : ℕ) : ℕ → ℕ
  | 0 => x
  | t+1 => let y := upSq s x t; ceilDiv (y*y) s

theorem floor_mul_le (n s : ℕ) : (n/s)*s ≤ n := Nat.div_mul_le_self n s

theorem le_ceil_mul (n : ℕ) {s : ℕ} (hs : 0<s) : n ≤ ceilDiv n s*s := by
  have h : (n+s-1)/s*s + (n+s-1)%s = n+s-1 := by
    simpa [Nat.mul_comm] using Nat.div_add_mod (n+s-1) s
  have hm := Nat.mod_lt (n+s-1) hs
  unfold ceilDiv
  omega

theorem floor_le {n s : ℕ} (hs : 0<s) : (n/s : ℕ) ≤ (n:ℚ)/s := by
  apply (le_div_iff₀ (by exact_mod_cast hs : (0:ℚ)<s)).2
  exact_mod_cast floor_mul_le n s

theorem le_ceil {n s : ℕ} (hs : 0<s) : (n:ℚ)/s ≤ (ceilDiv n s:ℕ) := by
  apply (div_le_iff₀ (by exact_mod_cast hs : (0:ℚ)<s)).2
  exact_mod_cast le_ceil_mul n hs

/-- Multiplication followed by division down is sound on nonnegative inputs. -/
theorem mul_down {s a b : ℕ} {x y : ℚ} (hs : 0<s)
    (hx : 0≤x) (_hy : 0≤y) (ha : (a:ℚ) ≤ s*x) (hb : (b:ℚ) ≤ s*y) :
    (a*b/s : ℕ) ≤ (s:ℚ)*(x*y) := by
  have hd : ((a*b/s:ℕ):ℚ)*s ≤ (a:ℚ)*b := by exact_mod_cast floor_mul_le (a*b) s
  have hm := mul_le_mul ha hb (by positivity : (0:ℚ)≤b) (mul_nonneg (by positivity) hx)
  have hp : (0:ℚ)<s := by exact_mod_cast hs
  nlinarith

/-- Multiplication followed by division up is sound on nonnegative inputs. -/
theorem mul_up {s a b : ℕ} {x y : ℚ} (hs : 0<s)
    (_hx : 0≤x) (hy : 0≤y) (ha : (s:ℚ)*x ≤ a) (hb : (s:ℚ)*y ≤ b) :
    (s:ℚ)*(x*y) ≤ (ceilDiv (a*b) s:ℕ) := by
  have hd : (a:ℚ)*b ≤ (ceilDiv (a*b) s:ℕ)* (s:ℚ) := by
    exact_mod_cast le_ceil_mul (a*b) hs
  have hm := mul_le_mul ha hb (mul_nonneg (by positivity) hy) (by positivity : (0:ℚ)≤a)
  have hp : (0:ℚ)<s := by exact_mod_cast hs
  nlinarith

theorem downSq_sound {s a : ℕ} {x : ℚ} (hs : 0<s) (hx : 0≤x)
    (ha : (a:ℚ) ≤ s*x) (t : ℕ) :
    (downSq s a t:ℕ) ≤ (s:ℚ)*x^(2^t) := by
  induction t with
  | zero => simpa [downSq] using ha
  | succ t ih =>
    have hh := mul_down hs (pow_nonneg hx (2^t)) (pow_nonneg hx (2^t)) ih ih
    simpa [downSq, pow_succ, pow_mul, pow_two] using hh

theorem upSq_sound {s a : ℕ} {x : ℚ} (hs : 0<s) (hx : 0≤x)
    (ha : (s:ℚ)*x ≤ a) (t : ℕ) :
    (s:ℚ)*x^(2^t) ≤ (upSq s a t:ℕ) := by
  induction t with
  | zero => simpa [upSq] using ha
  | succ t ih =>
    have hh := mul_up hs (pow_nonneg hx (2^t)) (pow_nonneg hx (2^t)) ih ih
    simpa [upSq, pow_succ, pow_mul, pow_two] using hh

/-- Initial division then `t` squarings: the Python `down_power` at `q=2^t`. -/
def powerLo (s num den t : ℕ) : ℕ := downSq s (s*num/den) t

def powerHi (s num den t : ℕ) : ℕ := upSq s (ceilDiv (s*num) den) t

theorem powerLo_sound {s num den : ℕ} (hs : 0<s) (hd : 0<den) (t : ℕ) :
    (powerLo s num den t:ℕ) ≤ (s:ℚ)*((num:ℚ)/den)^(2^t) := by
  apply downSq_sound hs (by positivity)
  have h := floor_le (n:=s*num) hd
  push_cast at h
  simpa [mul_div_assoc] using h

theorem powerHi_sound {s num den : ℕ} (hs : 0<s) (hd : 0<den) (t : ℕ) :
    (s:ℚ)*((num:ℚ)/den)^(2^t) ≤ (powerHi s num den t:ℕ) := by
  apply upSq_sound hs (by positivity)
  have h := le_ceil (n:=s*num) hd
  push_cast at h
  simpa [mul_div_assoc] using h

end FloorStudy.ForsRiskBounds
