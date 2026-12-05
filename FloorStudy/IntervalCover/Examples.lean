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
    rw [if_neg (by omega), if_pos (by omega)]
  · intro x hx
    have hx2 : (4 : ℕ) ≤ x := hx
    unfold classify
    rw [if_neg (by omega), if_neg (by omega)]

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

end FloorStudy.IntervalCover.Examples
