import Mathlib.Tactic

/-!
# Nested interval covers

A generic, finite-data certificate that a sequence of closed natural-number
intervals, followed by one unbounded tail interval, covers every natural
number from a given start onward. Each interval (including the tail) carries
a `reason`; the covering theorem `covers` combines per-piece implications
`reason → P ·` into a single global implication, for an arbitrary predicate
`P` on an arbitrary reason type `α`. This keeps the lemma generic over the
reason predicate, so both the q_s = 2^16 and q_s = 2^20 exclusion
certificates (FORS+C and PORS+FP) can instantiate it with their own notion
of "reason a shape is excluded".

Lower endpoints are *not* stored as free data: `Adjacent` checks that every
piece after the first begins exactly one past the previous piece's upper
endpoint (the tail's lower bound is likewise checked against the last
piece). This is the "dependent lower domain" required by the task: each
piece's stored `lo` must match the value forced by everything before it,
rather than being independently supplied.
-/

namespace FloorStudy.IntervalCover

/-- One finite closed interval `[lo, hi]` (allowing `lo = hi`, a one-point
interval) tagged with a reason. -/
structure Piece (α : Type) where
  lo : ℕ
  hi : ℕ
  reason : α

variable {α : Type}

/-- `Adjacent s l tailLo` holds when the pieces of `l`, read left to right
starting at `s`, are genuine nonempty intervals (`lo ≤ hi`), each beginning
exactly at the dependent value carried over from the previous piece (`s`
for the first piece, one past the previous piece's `hi` thereafter), and
the sequence ends by handing off to the unbounded tail starting at
`tailLo`. -/
def Adjacent : ℕ → List (Piece α) → ℕ → Prop
  | s, [], tailLo => tailLo = s
  | s, p :: rest, tailLo => p.lo = s ∧ p.lo ≤ p.hi ∧ Adjacent (p.hi + 1) rest tailLo

/-- `Sound P tailLo l tailReason` holds when every piece's reason implies
`P` throughout that piece, and the tail's reason implies `P` throughout the
unbounded tail `[tailLo, ∞)`. -/
def Sound (P : α → ℕ → Prop) (tailLo : ℕ) : List (Piece α) → α → Prop
  | [], tailReason => ∀ x, tailLo ≤ x → P tailReason x
  | p :: rest, tailReason =>
      (∀ x, p.lo ≤ x → x ≤ p.hi → P p.reason x) ∧ Sound P tailLo rest tailReason

/-- **Coverage.** If the pieces of `l` are adjacent, starting at `s` and
ending at the unbounded tail `[tailLo, ∞)`, and every reason (including the
tail's) is sound for `P`, then every `x ≥ s` is justified by some reason:
either the reason of the piece it falls in, including a one-point interval,
or the tail's reason when `x` lies beyond every finite piece. -/
theorem covers (P : α → ℕ → Prop) (l : List (Piece α)) :
    ∀ (s tailLo : ℕ) (tailReason : α),
      Adjacent s l tailLo → Sound P tailLo l tailReason →
      ∀ x, s ≤ x → ∃ reason, P reason x := by
  induction l with
  | nil =>
    intro s tailLo tailReason hadj hsound x hx
    have heq : tailLo = s := hadj
    exact ⟨tailReason, hsound x (by omega)⟩
  | cons p rest ih =>
    intro s tailLo tailReason hadj hsound x hx
    obtain ⟨hlo, hle, hrest⟩ := hadj
    obtain ⟨hp, hs⟩ := hsound
    subst hlo
    by_cases hxhi : x ≤ p.hi
    · exact ⟨p.reason, hp x hx hxhi⟩
    · exact ih (p.hi + 1) tailLo tailReason hrest hs x (by omega)

end FloorStudy.IntervalCover
