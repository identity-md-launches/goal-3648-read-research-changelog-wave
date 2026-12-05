import FloorStudy.IntervalCover.Cover

/-!
# Positive and failing examples for `FloorStudy.IntervalCover`

A toy three-way classification of the naturals (`zero`, `small`, `large`)
exercises `Adjacent`, `Sound` and `covers` on a one-point interval followed
by a bounded interval and an unbounded tail. Three further examples show
that `Adjacent` correctly rejects a hole between two finite pieces, a tail
that starts too late (leaving a value uncovered), and a piece whose
endpoints are given in the wrong order.
-/

namespace FloorStudy.IntervalCover.Examples

open FloorStudy.IntervalCover

/-- A toy size class, used only to exercise the generic cover lemma. -/
inductive Size where
  | zero
  | small
  | large

def classify (x : ℕ) : Size :=
  if x = 0 then .zero else if x ≤ 3 then .small else .large

/-- `[0,0]` (one-point interval) then `[1,3]`, then the tail `[4,∞)`. -/
def samplePieces : List (Piece Size) :=
  [{ lo := 0, hi := 0, reason := .zero }, { lo := 1, hi := 3, reason := .small }]

theorem sample_adjacent : Adjacent 0 samplePieces 4 := by
  refine ⟨rfl, Nat.le_refl 0, ?_⟩
  refine ⟨rfl, by decide, ?_⟩
  rfl

theorem sample_sound : Sound (fun r x => classify x = r) 4 samplePieces .large := by
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro x hx hx'
    have hx2 : (0 : ℕ) ≤ x := hx
    have hx2' : x ≤ (0 : ℕ) := hx'
    have hx0 : x = 0 := by omega
    subst hx0
    rfl
  · intro x hx hx'
    have hx2 : (1 : ℕ) ≤ x := hx
    have hx2' : x ≤ (3 : ℕ) := hx'
    unfold classify
    simp only [show x ≠ 0 by omega, show x ≤ 3 by omega, ite_false, ite_true]
  · intro x hx
    have hx2 : (4 : ℕ) ≤ x := hx
    unfold classify
    simp only [show x ≠ 0 by omega, show ¬ x ≤ 3 by omega, ite_false]

/-- **Positive example.** Every natural number is classified, witnessed by
the one-point interval, the bounded interval, or the infinite tail. -/
theorem sample_covers : ∀ x, 0 ≤ x → ∃ reason, classify x = reason :=
  covers (fun r x => classify x = r) samplePieces 0 4 .large sample_adjacent sample_sound

/-- **Failing example: a hole.** The second piece starts at `2`, skipping
the value `1`, instead of at the required `1`. -/
def holePieces : List (Piece Size) :=
  [{ lo := 0, hi := 0, reason := .zero }, { lo := 2, hi := 3, reason := .small }]

theorem hole_not_adjacent : ¬ Adjacent 0 holePieces 4 := by
  intro h
  obtain ⟨-, -, h2⟩ := h
  obtain ⟨hlo, -, -⟩ := h2
  have : (2 : ℕ) = 1 := hlo
  omega

/-- **Failing example: a missing tail.** The tail is declared to start at
`5`, so the value `4` (one past the last finite piece) is left uncovered. -/
theorem missing_tail_not_adjacent : ¬ Adjacent 0 samplePieces 5 := by
  intro h
  obtain ⟨-, -, h2⟩ := h
  obtain ⟨-, -, h3⟩ := h2
  have : (5 : ℕ) = 4 := h3
  omega

/-- **Failing example: wrong endpoints.** The second piece's bounds are
given in reverse order (`lo = 1 > hi = 0`), so it is not a genuine
interval. -/
def wrongEndpointPieces : List (Piece Size) :=
  [{ lo := 0, hi := 0, reason := .zero }, { lo := 1, hi := 0, reason := .small }]

theorem wrong_endpoint_not_adjacent : ¬ Adjacent 0 wrongEndpointPieces 4 := by
  intro h
  obtain ⟨-, -, h2⟩ := h
  obtain ⟨-, hle, -⟩ := h2
  have : (1 : ℕ) ≤ 0 := hle
  omega

/-- The executable checker agrees: the sample passes, the hole, missing
tail and wrong-endpoint certificates fail. -/
theorem sample_adjacentB : adjacentB 0 samplePieces 4 = true := by decide
theorem hole_adjacentB : adjacentB 0 holePieces 4 = false := by decide
theorem missing_tail_adjacentB : adjacentB 0 samplePieces 5 = false := by decide
theorem wrong_endpoint_adjacentB : adjacentB 0 wrongEndpointPieces 4 = false := by decide

/-- A failing example for soundness: the tail reason `.small` is not true on
`[4, ∞)`. -/
theorem wrong_tail_reason_unsound :
    ¬ Sound (fun r x => classify x = r) 4 samplePieces .small := by
  intro h
  have h4 := h.2.2 4 le_rfl
  simp [classify] at h4

/-! ## Nested example with a dependent lower domain

Domain: `x ≥ 0`, `y ≥ low x = x`. Goal: `x + 2*y ≠ 1`. -/

inductive Why where
  | x0
  | yPos
  | xBig

def WhyP : Why → ℕ → ℕ → Prop
  | .x0, x, _ => x = 0
  | .yPos, _, y => 1 ≤ y
  | .xBig, x, _ => 2 ≤ x

def goal (x y : ℕ) : Prop := x + 2 * y ≠ 1

theorem why_sound : ∀ r x y, WhyP r x y → goal x y := by
  intro r x y h
  cases r <;> simp only [WhyP] at h <;> simp only [goal] <;> omega

def low (x : ℕ) : ℕ := x

/-- Outer: `x ∈ [0,0]` (one point), `x ∈ [1,1]` (one point), tail `x ≥ 2`. -/
def nested : List (Piece (Inner Why)) :=
  [{ lo := 0, hi := 0, reason := { start := 0, pieces := [], tailLo := 0, tail := .x0 } },
   { lo := 1, hi := 1, reason :=
      { start := 1, pieces := [{ lo := 1, hi := 1, reason := .yPos }], tailLo := 2, tail := .yPos } }]

def nestedTail : Inner Why := { start := 0, pieces := [], tailLo := 0, tail := .xBig }

theorem nested_adjacent : Adjacent 0 nested 2 := by decide

theorem nested_sound : Sound (NestReason low WhyP) 2 nested nestedTail := by
  refine ⟨?_, ?_, ?_⟩
  · intro x h1 h2
    refine ⟨Nat.zero_le _, by decide, ?_⟩
    intro y _
    show x = 0
    exact Nat.le_antisymm h2 h1
  · intro x h1 h2
    refine ⟨?_, by decide, ?_, ?_⟩
    · show 1 ≤ x; exact h1
    · intro y hy _; exact hy
    · intro y hy; show 1 ≤ y; exact le_trans (by decide) hy
  · intro x hx
    refine ⟨Nat.zero_le _, by decide, ?_⟩
    intro y _
    exact hx

/-- **Positive nested example.** -/
theorem nested_covers : ∀ x, 0 ≤ x → ∀ y, low x ≤ y → goal x y :=
  covers_nested_imp low WhyP goal why_sound nested 0 2 nestedTail nested_adjacent nested_sound

/-- **Failing nested example: wrong inner start.** An inner certificate
starting at `2` for the slice `x = 1` leaves `(1, 1)` uncovered, because
the dependent lower domain begins at `low 1 = 1`. -/
def badInner : Inner Why :=
  { start := 2, pieces := [], tailLo := 2, tail := .yPos }

theorem bad_inner_rejected : ¬ NestReason low WhyP badInner 1 := by
  rintro ⟨h, -⟩
  exact absurd h (by decide)

/-- **Failing nested example: missing inner tail.** The inner tail is
declared from `3`, but the inner piece ends at `1`, so `y = 2` is a hole. -/
def holeInner : Inner Why :=
  { start := 1, pieces := [{ lo := 1, hi := 1, reason := .yPos }], tailLo := 3, tail := .yPos }

theorem hole_inner_rejected : ¬ NestReason low WhyP holeInner 1 := by
  rintro ⟨-, h, -⟩
  exact absurd h (by decide)

end FloorStudy.IntervalCover.Examples
