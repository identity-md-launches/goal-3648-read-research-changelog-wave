/-
Copyright: IdentityMD contributor network, floor-certificates / gas-inequalities.

# Headline EIP-7623 gas metric of the post-quantum signature track

This standalone module formalises the *track metric*

  `G(B, H) = max(16 B + round(36117.58 + 194.204 H), 40 B)`

with the exact decimal coefficients `36117.58` and `194.204` and Python-style
round-half-to-even, as integer arithmetic on naturals.

## Source definitions

Pinned to `nconsigny/EVM-SPHINCs-Parameters@00d4244949b27dd5e419d988037f55918b8aa7a6`,
file `costs.sage`:

* line 55 `GAS_CALLDATA_STANDARD_NONZERO = 16` and line 105 `calldata_standard_gas`:
  standard calldata gas `16 B` for `B` non-zero bytes (digests are treated as all
  non-zero, `zero_bytes = 0`, the default).
* line 56 `GAS_CALLDATA_7623_FLOOR_PER_TOKEN = 10`, line 98 `calldata_token_counts`
  (`tokens = zero + 4 * nonzero`) and line 110 `calldata_floor_gas`:
  EIP-7623 floor `10 * 4 B = 40 B`.
* line 129 `compute_total_verify_gas`, line 156
  `total_gas = max(standard_plus_compute_gas, floor_gas)`: the `max` shape.
* lines 60-61 `ASM_MODEL_INTERCEPT = 36117.58115183245`,
  `ASM_MODEL_PER_OP = 194.2041884816754`, and lines 702-734
  `estimate_contract_verify_gas`, which returns `int(round(INTERCEPT + PER_OP * ops))`.

## Calibrated Sage operation count versus raw `H`

In `costs.sage` the execution term is evaluated at the *calibrated operation proxy*
`ops = core + d * (wots_verify_ops + h / d)` (with a scheme-dependent `core`, e.g.
`(k - 1) * (a + 1) + 3` for `W+C_F+C`, or `2 mmax + k + 5 ceil_log2(k 2^a) + 27` for
`W+C_P+FP`), using the unrounded float coefficients above and Python `round` on a
float.  The *track metric* formalised here instead evaluates the truncated decimal
coefficients `36117.58` / `194.204` exactly (over `ℚ`) at the **raw verifier hash
count** `H` (`H ≤ 450` in the track's benchmark box).  The two coincide only when
`ops = H` and the coefficient truncation does not move the rounding; nothing in
this module identifies them.  This file is arithmetic on the stated metric only:
it characterises the track's gas formula, not any security property.
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace FloorStudy

/-! ## Definitions -/

/-- `1000 * (36117.58 + 194.204 * H)`, an exact natural number. -/
def execNum (H : Nat) : Nat := 36117580 + 194204 * H

/-- Integer division `n / d` rounded to nearest, ties to even (Python `round`). -/
def roundHalfEvenDiv (n d : Nat) : Nat :=
  if 2 * (n % d) < d then n / d
  else if d < 2 * (n % d) then n / d + 1
  else if (n / d) % 2 = 0 then n / d else n / d + 1

/-- Execution term `round(36117.58 + 194.204 * H)` with ties to even. -/
def execGas (H : Nat) : Nat := roundHalfEvenDiv (execNum H) 1000

/-- Headline gas `G(B, H) = max(16 B + round(36117.58 + 194.204 H), 40 B)`. -/
def headlineGas (B H : Nat) : Nat := max (16 * B + execGas H) (40 * B)

/-- Round-half-to-even of a rational (Python's `round` on an exact value).
Mathlib's `round` rounds ties *up*, so it is not used for the metric. -/
def ratRoundHalfEven (x : ℚ) : ℤ :=
  if x - ⌊x⌋ < 1 / 2 then ⌊x⌋
  else if 1 / 2 < x - ⌊x⌋ then ⌊x⌋ + 1
  else if ⌊x⌋ % 2 = 0 then ⌊x⌋ else ⌊x⌋ + 1

/-! ## Agreement with rounding the stated rational -/

theorem floor_natCast_div (n d : Nat) (hd : 0 < d) :
    ⌊((n : ℚ) / d)⌋ = ((n / d : Nat) : ℤ) := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hdecomp : (n : ℚ) = d * ((n / d : Nat) : ℚ) + ((n % d : Nat) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod n d).symm
  have hr : ((n % d : Nat) : ℚ) < d := by exact_mod_cast Nat.mod_lt n hd
  have hr0 : (0 : ℚ) ≤ ((n % d : Nat) : ℚ) := Nat.cast_nonneg _
  generalize n / d = q at *
  generalize n % d = r at *
  rw [Int.floor_eq_iff, Int.cast_natCast]
  constructor
  · rw [le_div_iff₀ hdq]; nlinarith
  · rw [div_lt_iff₀ hdq]; nlinarith

theorem roundHalfEvenDiv_eq_ratRound (n d : Nat) (hd : 0 < d) :
    ((roundHalfEvenDiv n d : Nat) : ℤ) = ratRoundHalfEven ((n : ℚ) / d) := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hfl := floor_natCast_div n d hd
  have hfrac : (n : ℚ) / d - ((⌊((n : ℚ) / d)⌋ : ℤ) : ℚ) = ((n % d : Nat) : ℚ) / d := by
    rw [hfl, Int.cast_natCast]
    have hdecomp : (n : ℚ) = d * ((n / d : Nat) : ℚ) + ((n % d : Nat) : ℚ) := by
      exact_mod_cast (Nat.div_add_mod n d).symm
    rw [eq_div_iff hdq.ne', sub_mul, div_mul_cancel₀ _ hdq.ne']
    linarith
  have hlt : ((n % d : Nat) : ℚ) / d < 1 / 2 ↔ 2 * (n % d) < d := by
    rw [div_lt_iff₀ hdq]
    constructor
    · intro h
      have : (2 * ((n % d : Nat) : ℚ)) < d := by linarith
      exact_mod_cast this
    · intro h
      have : (2 * ((n % d : Nat) : ℚ)) < d := by exact_mod_cast h
      linarith
  have hgt : 1 / 2 < ((n % d : Nat) : ℚ) / d ↔ d < 2 * (n % d) := by
    rw [lt_div_iff₀ hdq]
    constructor
    · intro h
      have : (d : ℚ) < 2 * ((n % d : Nat) : ℚ) := by linarith
      exact_mod_cast this
    · intro h
      have : (d : ℚ) < 2 * ((n % d : Nat) : ℚ) := by exact_mod_cast h
      linarith
  have hpar : (((n / d : Nat) : ℤ) % 2 = 0) ↔ (n / d) % 2 = 0 := by
    generalize n / d = q; omega
  unfold ratRoundHalfEven roundHalfEvenDiv
  rw [hfrac, hfl]
  by_cases h1 : 2 * (n % d) < d
  · rw [if_pos h1, if_pos (hlt.mpr h1)]
  · have h1' : ¬ ((n % d : Nat) : ℚ) / d < 1 / 2 := fun h => h1 (hlt.mp h)
    rw [if_neg h1, if_neg h1']
    by_cases h2 : d < 2 * (n % d)
    · rw [if_pos h2, if_pos (hgt.mpr h2), Nat.cast_add, Nat.cast_one]
    · have h2' : ¬ 1 / 2 < ((n % d : Nat) : ℚ) / d := fun h => h2 (hgt.mp h)
      rw [if_neg h2, if_neg h2']
      by_cases h3 : (n / d) % 2 = 0
      · rw [if_pos h3, if_pos (hpar.mpr h3)]
      · have h3' : ¬ (((n / d : Nat) : ℤ) % 2 = 0) := fun h => h3 (hpar.mp h)
        rw [if_neg h3, if_neg h3', Nat.cast_add, Nat.cast_one]

/-- `1000 * (36117.58 + 194.204 H)` is exactly `execNum H`. -/
theorem exec_rational_eq (H : Nat) :
    (36117.58 + 194.204 * (H : ℚ)) = (execNum H : ℚ) / 1000 := by
  unfold execNum
  push_cast
  norm_num
  ring

/-- **Agreement**: `execGas H` is the stated rational `36117.58 + 194.204 H`
rounded to nearest, ties to even. -/
theorem execGas_eq_ratRound (H : Nat) :
    ((execGas H : Nat) : ℤ) = ratRoundHalfEven (36117.58 + 194.204 * (H : ℚ)) := by
  rw [exec_rational_eq, execGas, roundHalfEvenDiv_eq_ratRound _ _ (by norm_num)]
  norm_num

/-- Agreement for the headline gas, stated over `ℤ` with the rational term. -/
theorem headlineGas_eq_rat (B H : Nat) :
    ((headlineGas B H : Nat) : ℤ) =
      max (16 * (B : ℤ) + ratRoundHalfEven (36117.58 + 194.204 * (H : ℚ))) (40 * (B : ℤ)) := by
  rw [← execGas_eq_ratRound, headlineGas]
  push_cast
  rfl

/-! ## Bounds on the execution term -/

/-- Exact `<`-characterisation of the rounded execution term by the raw numerator. -/
theorem execGas_lt_iff (H c : Nat) :
    execGas H < c ↔
      execNum H + 500 < 1000 * c ∨ (execNum H + 500 = 1000 * c ∧ c % 2 = 1) := by
  unfold execGas roundHalfEvenDiv
  split_ifs <;> omega

/-- Exact `≤`-characterisation of the rounded execution term by the raw numerator. -/
theorem execGas_le_iff (H c : Nat) :
    execGas H ≤ c ↔
      execNum H < 1000 * c + 500 ∨ (execNum H = 1000 * c + 500 ∧ c % 2 = 0) := by
  unfold execGas roundHalfEvenDiv
  split_ifs <;> omega

/-- Rounding moves the floor quotient by at most one. -/
theorem roundHalfEvenDiv_bounds (n d : Nat) :
    n / d ≤ roundHalfEvenDiv n d ∧ roundHalfEvenDiv n d ≤ n / d + 1 := by
  unfold roundHalfEvenDiv
  split_ifs <;> omega

theorem execGas_strictMono : StrictMono execGas := by
  intro H H' h
  have h1 := roundHalfEvenDiv_bounds (execNum H) 1000
  have h2 := roundHalfEvenDiv_bounds (execNum H') 1000
  have h3 : execNum H + 194204 ≤ execNum H' := by unfold execNum; omega
  unfold execGas
  omega

theorem execGas_mono : Monotone execGas := execGas_strictMono.monotone

/-! ## Monotonicity of the headline gas -/

theorem headlineGas_mono_left {B B' : Nat} (H : Nat) (h : B ≤ B') :
    headlineGas B H ≤ headlineGas B' H := by
  unfold headlineGas
  exact max_le_max (by omega) (by omega)

theorem headlineGas_mono_right (B : Nat) {H H' : Nat} (h : H ≤ H') :
    headlineGas B H ≤ headlineGas B H' := by
  unfold headlineGas
  exact max_le_max (by have := execGas_mono h; omega) le_rfl

theorem headlineGas_mono {B B' H H' : Nat} (hB : B ≤ B') (hH : H ≤ H') :
    headlineGas B H ≤ headlineGas B' H' :=
  (headlineGas_mono_left H hB).trans (headlineGas_mono_right B' hH)

theorem headlineGas_strictMono_right_of_exec (B : Nat) {H H' : Nat}
    (hexec : 40 * B ≤ 16 * B + execGas H) (h : H < H') :
    headlineGas B H < headlineGas B H' := by
  have := execGas_strictMono h
  unfold headlineGas
  omega

/-! ## Strict-improvement test -/

/-- **Strict improvement, general form**: `G(B,H) < g` iff the floor term and the
standard-plus-execution term are both below `g`. -/
theorem headlineGas_lt_iff (B H g : Nat) :
    headlineGas B H < g ↔ 16 * B + execGas H < g ∧ 40 * B < g := by
  unfold headlineGas
  exact max_lt_iff

theorem headlineGas_le_iff (B H g : Nat) :
    headlineGas B H ≤ g ↔ 16 * B + execGas H ≤ g ∧ 40 * B ≤ g := by
  unfold headlineGas
  exact max_le_iff

/-- **Strict improvement, for fixed `B`**: a simultaneous byte bound (`40 B < g`)
and an execution bound on the raw numerator `execNum H = 36117580 + 194204 H`
with budget `c = g - 16 B`. -/
theorem headlineGas_lt_iff_bounds (B H g : Nat) :
    headlineGas B H < g ↔
      40 * B < g ∧
        (execNum H + 500 < 1000 * (g - 16 * B) ∨
          (execNum H + 500 = 1000 * (g - 16 * B) ∧ (g - 16 * B) % 2 = 1)) := by
  rw [headlineGas_lt_iff, ← execGas_lt_iff]
  omega

/-! ## Instantiations at the headline values 127520 and 147693 -/

theorem headlineGas_3188_208 : headlineGas 3188 208 = 127520 := by decide
theorem headlineGas_3672_272 : headlineGas 3672 272 = 147693 := by decide
theorem headlineGas_2792_449 : headlineGas 2792 449 = 167987 := by decide
theorem headlineGas_3000_450 : headlineGas 3000 450 = 171509 := by decide

theorem execGas_208 : execGas 208 = 76512 := by decide
theorem execGas_272 : execGas 272 = 88941 := by decide
theorem execGas_449 : execGas 449 = 123315 := by decide
theorem execGas_450 : execGas 450 = 123509 := by decide

/-- At `(3188, 208)` both branches of the `max` are tight: `16*3188 + 76512 = 40*3188`. -/
theorem headlineGas_3188_208_both_tight :
    16 * 3188 + execGas 208 = 127520 ∧ 40 * 3188 = 127520 := by decide

/-- Beating `127520` strictly needs `B ≤ 3187` and `16 B + exec < 127520`. -/
theorem lt_127520_iff (B H : Nat) :
    headlineGas B H < 127520 ↔ B ≤ 3187 ∧ 16 * B + execGas H < 127520 := by
  rw [headlineGas_lt_iff]; omega

/-- Matching `127520` (equality allowed) needs `B ≤ 3188` and `16 B + exec ≤ 127520`. -/
theorem le_127520_iff (B H : Nat) :
    headlineGas B H ≤ 127520 ↔ B ≤ 3188 ∧ 16 * B + execGas H ≤ 127520 := by
  rw [headlineGas_le_iff]; omega

/-- With `B = 3188` the floor `40 B = 127520` already rules out strict improvement. -/
theorem not_lt_127520_at_3188 (H : Nat) : ¬ headlineGas 3188 H < 127520 := by
  rw [lt_127520_iff]; omega

/-- With `B = 3188`, the value `127520` is attained exactly for `H ≤ 208`. -/
theorem eq_127520_at_3188_iff (H : Nat) : headlineGas 3188 H = 127520 ↔ H ≤ 208 := by
  have hle := le_127520_iff 3188 H
  have hnlt := not_lt_127520_at_3188 H
  have key : 16 * 3188 + execGas H ≤ 127520 ↔ H ≤ 208 := by
    rw [show (16 * 3188 + execGas H ≤ 127520) ↔ execGas H ≤ 76512 by omega,
      execGas_le_iff]
    unfold execNum; omega
  constructor
  · intro h
    exact key.mp (hle.mp h.le).2
  · intro h
    have := hle.mpr ⟨le_rfl, key.mpr h⟩
    omega

/-- Beating `147693` strictly needs `B ≤ 3692` and `16 B + exec < 147693`. -/
theorem lt_147693_iff (B H : Nat) :
    headlineGas B H < 147693 ↔ B ≤ 3692 ∧ 16 * B + execGas H < 147693 := by
  rw [headlineGas_lt_iff]; omega

theorem le_147693_iff (B H : Nat) :
    headlineGas B H ≤ 147693 ↔ B ≤ 3692 ∧ 16 * B + execGas H ≤ 147693 := by
  rw [headlineGas_le_iff]; omega

/-- With `B = 3672`, `G < 147693` iff `H ≤ 271`. -/
theorem lt_147693_at_3672_iff (H : Nat) : headlineGas 3672 H < 147693 ↔ H ≤ 271 := by
  rw [headlineGas_lt_iff_bounds]; unfold execNum; omega

/-- With `B = 3672`, `G = 147693` iff `H = 272`. -/
theorem eq_147693_at_3672_iff (H : Nat) : headlineGas 3672 H = 147693 ↔ H = 272 := by
  have hlt := lt_147693_at_3672_iff H
  have hle := le_147693_iff 3672 H
  have key : 16 * 3672 + execGas H ≤ 147693 ↔ H ≤ 272 := by
    rw [show (16 * 3672 + execGas H ≤ 147693) ↔ execGas H ≤ 88941 by omega,
      execGas_le_iff]
    unfold execNum; omega
  constructor
  · intro h
    have h1 := key.mp (hle.mp h.le).2
    have h2 : ¬ H ≤ 271 := fun h' => absurd (hlt.mpr h') (by omega)
    omega
  · intro h; subst h; decide

/-! ## Half-integer test at `H = 230` -/

theorem execNum_230 : execNum 230 = 80784500 := by decide

/-- The stated rational is exactly the half-integer `80784.5` at `H = 230`. -/
theorem exec_rational_230 : (36117.58 + 194.204 * ((230 : Nat) : ℚ)) = 80784.5 := by
  norm_num

/-- Ties go to the even neighbour: `round(80784.5) = 80784`. -/
theorem execGas_230 : execGas 230 = 80784 := by decide

theorem ratRoundHalfEven_230 :
    ratRoundHalfEven (36117.58 + 194.204 * ((230 : Nat) : ℚ)) = 80784 := by
  rw [← execGas_eq_ratRound, execGas_230]; rfl

/-- Mathlib's `round` (ties up) would give `80785`; the metric does not use it. -/
theorem mathlib_round_230 : round (80784.5 : ℚ) = 80785 := by
  rw [round_eq, Int.floor_eq_iff]; norm_num

end FloorStudy
