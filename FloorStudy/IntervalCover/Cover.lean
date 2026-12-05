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

/-- **Coverage, implication form.** If every reason (including the tail's)
implies a fixed goal `Q`, a checked adjacent and sound cover proves `Q x`
for every `x ≥ s`, including a one-point piece and the infinite tail. -/
theorem covers_imp (P : α → ℕ → Prop) (Q : ℕ → Prop) (hPQ : ∀ r x, P r x → Q x)
    (l : List (Piece α)) (s tailLo : ℕ) (tailReason : α)
    (hadj : Adjacent s l tailLo) (hsound : Sound P tailLo l tailReason) :
    ∀ x, s ≤ x → Q x := by
  intro x hx
  obtain ⟨r, hr⟩ := covers P l s tailLo tailReason hadj hsound x hx
  exact hPQ r x hr

/-- **Coverage, located form.** The reason found for `x` is either the reason
of a listed piece whose closed interval contains `x`, or the tail's reason
with `x ≥ tailLo`. -/
theorem covers_located (P : α → ℕ → Prop) (l : List (Piece α)) :
    ∀ (s tailLo : ℕ) (tailReason : α),
      Adjacent s l tailLo → Sound P tailLo l tailReason →
      ∀ x, s ≤ x →
        (∃ p ∈ l, p.lo ≤ x ∧ x ≤ p.hi ∧ P p.reason x) ∨
        (tailLo ≤ x ∧ P tailReason x) := by
  induction l with
  | nil =>
    intro s tailLo tailReason hadj hsound x hx
    have heq : tailLo = s := hadj
    exact Or.inr ⟨by omega, hsound x (by omega)⟩
  | cons p rest ih =>
    intro s tailLo tailReason hadj hsound x hx
    obtain ⟨hlo, hle, hrest⟩ := hadj
    obtain ⟨hp, hs⟩ := hsound
    by_cases hxhi : x ≤ p.hi
    · exact Or.inl ⟨p, List.mem_cons_self .., by omega, hxhi, hp x (by omega) hxhi⟩
    · rcases ih (p.hi + 1) tailLo tailReason hrest hs x (by omega) with
        ⟨q, hq, h1, h2, h3⟩ | h
      · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, h1, h2, h3⟩
      · exact Or.inr h

/-! ## Executable adjacency check -/

/-- Boolean adjacency checker, suitable for `decide` on concrete
certificates. -/
def adjacentB : ℕ → List (Piece α) → ℕ → Bool
  | s, [], tailLo => tailLo == s
  | s, p :: rest, tailLo => (p.lo == s) && decide (p.lo ≤ p.hi) && adjacentB (p.hi + 1) rest tailLo

theorem adjacentB_iff (l : List (Piece α)) :
    ∀ s tailLo, adjacentB s l tailLo = true ↔ Adjacent s l tailLo := by
  induction l with
  | nil => intro s tailLo; simp [adjacentB, Adjacent]
  | cons p rest ih =>
    intro s tailLo
    simp only [adjacentB, Adjacent, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

instance (s : ℕ) (l : List (Piece α)) (tailLo : ℕ) : Decidable (Adjacent s l tailLo) :=
  decidable_of_iff _ (adjacentB_iff l s tailLo)

/-! ## Nested covers with dependent lower domains

The next coordinate `y` ranges over `y ≥ low x`, a lower bound that depends
on the current coordinate `x`. An outer piece carries, as its reason, an
`Inner` certificate for `y`; it is sound for `x` when the inner start lies at
or below `low x` and the inner cover is adjacent and sound for the
coordinate-`x` slice of the predicate. Since `covers` is generic over the
reason type, deeper nests are obtained by taking `α` itself to be an inner
certificate type and iterating `NestReason`. -/

/-- A one-coordinate cover certificate: adjacent pieces from `start`,
then an unbounded tail from `tailLo` with reason `tail`. -/
structure Inner (α : Type) where
  start : ℕ
  pieces : List (Piece α)
  tailLo : ℕ
  tail : α

/-- Validity of an inner certificate for a reason predicate. -/
def Inner.Valid (P : α → ℕ → Prop) (c : Inner α) : Prop :=
  Adjacent c.start c.pieces c.tailLo ∧ Sound P c.tailLo c.pieces c.tail

theorem Inner.covers {P : α → ℕ → Prop} {c : Inner α} (h : c.Valid P) :
    ∀ y, c.start ≤ y → ∃ r, P r y :=
  FloorStudy.IntervalCover.covers P c.pieces c.start c.tailLo c.tail h.1 h.2

/-- The reason predicate carried by an outer piece in a nested cover: the
inner certificate starts at or below the dependent lower bound `low x` and
is valid for the slice `P · x ·`. -/
def NestReason (low : ℕ → ℕ) (P : α → ℕ → ℕ → Prop) (c : Inner α) (x : ℕ) : Prop :=
  c.start ≤ low x ∧ c.Valid (fun r y => P r x y)

/-- **Nested coverage.** Checked outer adjacency, plus inner certificates
whose starts respect the dependent lower domain `y ≥ low x`, cover every
pair `(x, y)` with `x ≥ s` and `y ≥ low x`. -/
theorem covers_nested (low : ℕ → ℕ) (P : α → ℕ → ℕ → Prop)
    (l : List (Piece (Inner α))) (s tailLo : ℕ) (tail : Inner α)
    (hadj : Adjacent s l tailLo) (hsound : Sound (NestReason low P) tailLo l tail) :
    ∀ x, s ≤ x → ∀ y, low x ≤ y → ∃ r, P r x y := by
  intro x hx
  obtain ⟨c, hc1, hc2⟩ := covers (NestReason low P) l s tailLo tail hadj hsound x hx
  intro y hy
  exact Inner.covers hc2 y (le_trans hc1 hy)

/-- **Nested coverage, implication form**, for a terminal goal `Q x y`
implied by every reason. -/
theorem covers_nested_imp (low : ℕ → ℕ) (P : α → ℕ → ℕ → Prop) (Q : ℕ → ℕ → Prop)
    (hPQ : ∀ r x y, P r x y → Q x y)
    (l : List (Piece (Inner α))) (s tailLo : ℕ) (tail : Inner α)
    (hadj : Adjacent s l tailLo) (hsound : Sound (NestReason low P) tailLo l tail) :
    ∀ x, s ≤ x → ∀ y, low x ≤ y → Q x y := by
  intro x hx y hy
  obtain ⟨r, hr⟩ := covers_nested low P l s tailLo tail hadj hsound x hx y hy
  exact hPQ r x y hr

end FloorStudy.IntervalCover
