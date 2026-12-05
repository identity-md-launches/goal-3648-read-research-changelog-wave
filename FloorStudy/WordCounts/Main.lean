import FloorStudy.Prior

/-!
# Exact WOTS+C digit-sum layer counts

`Fintype.card {x : Fin l → Fin w // ∑ i, (x i).val = s}` for *every* `w l s`, as a
computable packed coefficient: with any base `B > w^l + 1`,

  card = ((∑_{d<w} B^d)^l / B^s % B) % (B-1),

the coefficient of `X^s` in `(1 + X + … + X^(w-1))^l` read off a carry-safe base-`B`
evaluation (no coefficient exceeds `w^l < B - 1`). Built on the prior
`PorsWords.actual_card` and `PorsDecode.decode` (Hrishikesh Huilgolkar, `FloorStudy/Prior.lean`).

Also: the complement symmetry `s ↦ l*(w-1) - s`, vanishing above `l*(w-1)`, exact grinding
ceilings for both families' `attempts`, the `layer_bound` tail in complement form, and kernel
evaluations at the attainment witnesses (5,56,160) and (6,50,180).
-/

namespace FloorStudy.WordCounts

open Finset

/-- The WOTS+C digit-sum layer (definitionally every prior `PorsRadix.layer`). -/
abbrev Layer (w l s : ℕ) := {x : Fin l → Fin w // ∑ i, (x i).val = s}

/-- The generating polynomial `1 + X + … + X^(w-1)` evaluated at `B`. -/
def digitPoly (B w : ℕ) : ℕ := ∑ d ∈ range w, B^d

/-- Coefficient of `X^s` in `digitPoly^l`, read at base `B`. -/
def packedAt (B w l s : ℕ) : ℕ := ((digitPoly B w)^l / B^s % B) % (B-1)

/-- The canonical carry-safe base. -/
def base (w l : ℕ) : ℕ := w^l + 2

/-- The computable count of the layer. -/
def count (w l s : ℕ) : ℕ := packedAt (base w l) w l s

/-- The complementary digit sum (remaining chain steps), `D = l*(w-1) - s`. -/
def complement (w l s : ℕ) : ℕ := l*(w-1) - s

/-- Exact expected grinding attempts `⌈w^l / count⌉`. -/
def ceilAttempts (w l s : ℕ) : ℕ := (w^l + count w l s - 1) / count w l s

open B_c442b0087dece921ddc60b1c71135369fe26187f5745474c3fb4e2b2f1e8ebcb

private theorem len (w l : ℕ) : (PorsWords.sums w l).length = w^l := by
  induction l with
  | zero => simp [PorsWords.sums]
  | succ l ih =>
    simp only [PorsWords.sums,
      List.length_flatMap] at ih ⊢
    simp [ih, pow_succ, Nat.mul_comm]

private theorem shift (B d : ℕ) (xs : List ℕ) :
    PorsDecode.value B (xs.map (d+·)) = B^d * PorsDecode.value B xs := by
  induction xs with
  | nil => simp [PorsDecode.value]
  | cons x xs ih =>
    simp only [PorsDecode.value,
      List.map_cons, List.sum_cons] at *
    rw [ih, pow_add, Nat.mul_add]

private theorem value_append (B : ℕ) (a b : List ℕ) : PorsDecode.value B (a++b) = PorsDecode.value B a + PorsDecode.value B b := by
  simp [PorsDecode.value]

private theorem concat_value (B : ℕ) (xs ds : List ℕ) :
    PorsDecode.value B (ds.flatMap fun d ↦ xs.map (d+·)) = PorsDecode.value B ds * PorsDecode.value B xs := by
  induction ds with
  | nil => simp [PorsDecode.value]
  | cons d ds ih =>
    rw [List.flatMap_cons, value_append, shift, ih]
    simp [PorsDecode.value, Nat.add_mul]

private theorem value_range (B w : ℕ) : PorsDecode.value B (List.range w) = digitPoly B w := by
  induction w with
  | zero => simp [PorsDecode.value, digitPoly]
  | succ w ih =>
    rw [List.range_succ, value_append, ih]
    simp [PorsDecode.value, digitPoly, sum_range_succ]

private theorem evaluated (B w l : ℕ) : PorsDecode.value B (PorsWords.sums w l) = (digitPoly B w)^l := by
  induction l with
  | zero => simp [PorsWords.sums,
      PorsDecode.value]
  | succ l ih =>
    have e : PorsWords.sums w (l+1) = (List.range w).flatMap fun d ↦ (PorsWords.sums w l).map (d+·) := rfl
    rw [e, concat_value, ih, value_range, pow_succ, Nat.mul_comm]

/-- **Packed coefficient formula**, for every radix, length and digit sum, at any base
    `B` with `w^l + 1 < B`. -/
theorem card_eq_packedAt (B w l s : ℕ) (hB : w^l + 1 < B) :
    Fintype.card (Layer w l s) = packedAt B w l s := by
  rw [_root_.B_c442b0087dece921ddc60b1c71135369fe26187f5745474c3fb4e2b2f1e8ebcb.PorsWords.actual_card]
  have less (L U : ℕ) : (PorsDecode.bucket L U (PorsWords.sums w l)).length ≤ w^l := by
    rw [← len]
    exact List.length_filter_le ..
  have eq := _root_.B_c442b0087dece921ddc60b1c71135369fe26187f5745474c3fb4e2b2f1e8ebcb.PorsDecode.decode
    (B:=B) (L:=s) (U:=1) (cut:=0) (by omega) (PorsWords.sums w l)
    (dvd_zero _) (by have := less 0 s; omega) (by have := less s 1; omega)
  rw [Nat.mod_zero, evaluated, pow_one] at eq
  exact eq.symm

/-- The packed formula at the canonical base `w^l + 2`. -/
theorem card_eq_count (w l s : ℕ) : Fintype.card (Layer w l s) = count w l s :=
  card_eq_packedAt _ w l s (by unfold base; omega)

/-- Every base above `w^l + 1` reads the same coefficient. -/
theorem count_eq_packedAt (B w l s : ℕ) (hB : w^l + 1 < B) : count w l s = packedAt B w l s :=
  (card_eq_count w l s).symm.trans (card_eq_packedAt B w l s hB)

private theorem flip_sum {w l : ℕ} (x : Fin l → Fin w) :
    (∑ i, (w - 1 - (x i).val)) + ∑ i, (x i).val = l*(w-1) := by
  rw [← sum_add_distrib]
  have he (i : Fin l) : w - 1 - (x i).val + (x i).val = w - 1 := by
    have := (x i).isLt
    omega
  simp [he]

private def flip {w l : ℕ} (x : Fin l → Fin w) : Fin l → Fin w :=
  fun i ↦ ⟨w - 1 - (x i).val, by have := (x i).isLt; omega⟩

private theorem flip_flip {w l : ℕ} (x : Fin l → Fin w) : flip (flip x) = x := by
  funext i
  apply Fin.ext
  simp only [flip]
  have := (x i).isLt
  omega

/-- **Complement symmetry**: the layer at `s` and at `D = l*(w-1) - s` have equal size. -/
theorem card_complement (w l s : ℕ) (hs : s ≤ l*(w-1)) :
    Fintype.card (Layer w l s) = Fintype.card (Layer w l (complement w l s)) := by
  apply Fintype.card_congr
  refine
    { toFun := fun x ↦ ⟨flip x.val, ?_⟩
      invFun := fun y ↦ ⟨flip y.val, ?_⟩
      left_inv := fun x ↦ Subtype.ext (flip_flip x.val)
      right_inv := fun y ↦ Subtype.ext (flip_flip y.val) }
  · have h := flip_sum x.val
    have hx : ∑ i, (x.val i).val = s := x.property
    show ∑ i, (w - 1 - (x.val i).val) = l*(w-1) - s
    omega
  · have h := flip_sum y.val
    have hy : ∑ i, (y.val i).val = l*(w-1) - s := y.property
    show ∑ i, (w - 1 - (y.val i).val) = s
    omega

theorem count_complement (w l s : ℕ) (hs : s ≤ l*(w-1)) :
    count w l s = count w l (complement w l s) := by
  rw [← card_eq_count, ← card_eq_count]
  exact card_complement w l s hs

/-- Above the maximal digit sum the layer is empty. -/
theorem card_eq_zero_of_lt (w l s : ℕ) (hs : l*(w-1) < s) : Fintype.card (Layer w l s) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun x ↦ ?_⟩
  have h := flip_sum x.val
  have hx : ∑ i, (x.val i).val = s := x.property
  omega

/-- A positive count forces an attainable sum. -/
theorem le_of_card_pos {w l s : ℕ} (h : 0 < Fintype.card (Layer w l s)) : s ≤ l*(w-1) := by
  by_contra! c
  rw [card_eq_zero_of_lt w l s c] at h
  exact lt_irrefl 0 h

/-- **Tail bound** (prior `layer_bound`) in complement form `D = l*(w-1) - s`, monotone in `D`. -/
theorem card_le_tail (w l s V : ℕ) (hl : 0 < l) (hD : complement w l s ≤ V) :
    Fintype.card (Layer w l s) ≤ (l + V - 1).choose (l-1) := by
  have h := _root_.B_5dd2893b54bc1e9f6eee0343a5457b1251d86f7b559d32ce97e38ad6a8dec444.PorsRadix.layer_bound w l s hl
  have e : (w-1)*l - s = complement w l s := by unfold complement; rw [Nat.mul_comm]
  rw [e] at h
  exact h.trans (Nat.choose_le_choose _ (by omega))

/-- Exact ceiling: `ceilAttempts` is the least `t` with `w^l ≤ t * count`. -/
theorem ceilAttempts_spec {w l s : ℕ} (live : 0 < count w l s) (t : ℕ) :
    ceilAttempts w l s ≤ t ↔ w^l ≤ t * count w l s := by
  unfold ceilAttempts
  rw [← Nat.ceilDiv_eq_add_pred_div, ceilDiv_le_iff_le_mul live, Nat.mul_comm]

theorem le_ceilAttempts_mul {w l s : ℕ} (live : 0 < count w l s) :
    w^l ≤ ceilAttempts w l s * count w l s :=
  (ceilAttempts_spec live _).mp le_rfl

/-- Reject an attempts budget using the tail bound without evaluating the packed count. -/
theorem attempts_gt_of_tail {w l s V t : ℕ} (hl : 0 < l)
    (hD : complement w l s ≤ V) (live : 0 < Fintype.card (Layer w l s))
    (shortfall : t * (l + V - 1).choose (l-1) < w^l) :
    t < ceilAttempts w l s := by
  have bound := card_le_tail w l s V hl hD
  rw [card_eq_count] at bound live
  apply lt_of_not_ge
  intro ht
  exact (not_le_of_gt shortfall)
    (((ceilAttempts_spec live t).mp ht).trans (Nat.mul_le_mul_left t bound))

/-- The PORS+FP family's grinding count is the exact ceiling. -/
theorem pors_attempts_eq (w l s : ℕ) :
    _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix.attempts w l s =
      ceilAttempts w l s := by
  unfold _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix.attempts ceilAttempts
  rw [card_eq_count]

/-- The FORS+C family's grinding count is the exact ceiling. -/
theorem fors_attempts_eq (w l s : ℕ) :
    _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.PorsRadix.attempts w l s =
      ceilAttempts w l s := by
  unfold _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.PorsRadix.attempts ceilAttempts
  rw [card_eq_count]

/-! ## Kernel evaluations at the attainment witnesses (`certificates/attainment/witnesses.json`) -/

/-- q_s = 2^16 witness: w=5, l=56, S=160 (D = 64), packed at base 2^131. -/
theorem eval_5_56_160 :
    count 5 56 160 = 1295964608183054071268961816955863 ∧
    count 5 56 (complement 5 56 160) = 1295964608183054071268961816955863 ∧
    ceilAttempts 5 56 160 = 1070847 := by
  have c : count 5 56 160 = 1295964608183054071268961816955863 := by
    rw [count_eq_packedAt (2^131) _ _ _ (by decide)]
    decide +kernel
  refine ⟨c, (count_complement 5 56 160 (by decide)).symm.trans c, ?_⟩
  unfold ceilAttempts
  rw [c]
  decide +kernel

/-- q_s = 2^20 witness: w=6, l=50, S=180 (D = 70), packed at base 2^130. -/
theorem eval_6_50_180 :
    count 6 50 180 = 583311340952280327232898573684065 ∧
    count 6 50 (complement 6 50 180) = 583311340952280327232898573684065 ∧
    ceilAttempts 6 50 180 = 1385678 := by
  have c : count 6 50 180 = 583311340952280327232898573684065 := by
    rw [count_eq_packedAt (2^130) _ _ _ (by decide)]
    decide +kernel
  refine ⟨c, (count_complement 6 50 180 (by decide)).symm.trans c, ?_⟩
  unfold ceilAttempts
  rw [c]
  decide +kernel

/-- The witness layers as typed `Fintype.card` facts, with their exact grinding ceilings. -/
theorem witness_layers :
    Fintype.card (Layer 5 56 160) = 1295964608183054071268961816955863 ∧
    Fintype.card (Layer 6 50 180) = 583311340952280327232898573684065 ∧
    ceilAttempts 5 56 160 = 1070847 ∧ ceilAttempts 6 50 180 = 1385678 :=
  ⟨(card_eq_count ..).trans eval_5_56_160.1, (card_eq_count ..).trans eval_6_50_180.1,
    eval_5_56_160.2.2, eval_6_50_180.2.2⟩

end FloorStudy.WordCounts
