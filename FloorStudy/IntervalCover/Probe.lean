import FloorStudy.IntervalCover.Cover
import FloorStudy.IntervalCover.Examples

/-!
# Typed probe for `FloorStudy.IntervalCover`

Each theorem independently restates its proposition, is proved by the
exported declaration under test, and has its axioms printed. The reason
predicate is arbitrary (`α`, `P`), so the q_s = 2^16 and q_s = 2^20
exclusion certificates can both instantiate the lemmas.
-/

namespace FloorStudy.IntervalCover.Probe

open FloorStudy.IntervalCover

theorem probe_covers {α : Type} (P : α → ℕ → Prop) (l : List (Piece α))
    (s tailLo : ℕ) (tailReason : α) (hadj : Adjacent s l tailLo)
    (hsound : Sound P tailLo l tailReason) :
    ∀ x, s ≤ x → ∃ reason, P reason x :=
  covers P l s tailLo tailReason hadj hsound

theorem probe_covers_imp {α : Type} (P : α → ℕ → Prop) (Q : ℕ → Prop)
    (hPQ : ∀ r x, P r x → Q x) (l : List (Piece α)) (s tailLo : ℕ) (tailReason : α)
    (hadj : Adjacent s l tailLo) (hsound : Sound P tailLo l tailReason) :
    ∀ x, s ≤ x → Q x :=
  covers_imp P Q hPQ l s tailLo tailReason hadj hsound

theorem probe_covers_located {α : Type} (P : α → ℕ → Prop) (l : List (Piece α))
    (s tailLo : ℕ) (tailReason : α) (hadj : Adjacent s l tailLo)
    (hsound : Sound P tailLo l tailReason) :
    ∀ x, s ≤ x →
      (∃ p ∈ l, p.lo ≤ x ∧ x ≤ p.hi ∧ P p.reason x) ∨ (tailLo ≤ x ∧ P tailReason x) :=
  covers_located P l s tailLo tailReason hadj hsound

theorem probe_adjacentB_iff {α : Type} (l : List (Piece α)) (s tailLo : ℕ) :
    adjacentB s l tailLo = true ↔ Adjacent s l tailLo :=
  adjacentB_iff l s tailLo

theorem probe_covers_nested {α : Type} (low : ℕ → ℕ) (P : α → ℕ → ℕ → Prop)
    (l : List (Piece (Inner α))) (s tailLo : ℕ) (tail : Inner α)
    (hadj : Adjacent s l tailLo)
    (hsound : Sound (fun (c : Inner α) x =>
        c.start ≤ low x ∧ Adjacent c.start c.pieces c.tailLo ∧
          Sound (fun r y => P r x y) c.tailLo c.pieces c.tail) tailLo l tail) :
    ∀ x, s ≤ x → ∀ y, low x ≤ y → ∃ r, P r x y :=
  covers_nested low P l s tailLo tail hadj hsound

theorem probe_covers_nested_imp {α : Type} (low : ℕ → ℕ) (P : α → ℕ → ℕ → Prop)
    (Q : ℕ → ℕ → Prop) (hPQ : ∀ r x y, P r x y → Q x y)
    (l : List (Piece (Inner α))) (s tailLo : ℕ) (tail : Inner α)
    (hadj : Adjacent s l tailLo) (hsound : Sound (NestReason low P) tailLo l tail) :
    ∀ x, s ≤ x → ∀ y, low x ≤ y → Q x y :=
  covers_nested_imp low P Q hPQ l s tailLo tail hadj hsound

/-! Examples: positive (one-point interval, bounded interval, infinite tail;
nested with dependent lower domain) and failing (hole, missing tail, wrong
endpoints, wrong tail reason, wrong inner start, inner hole). -/

theorem probe_example_covers :
    ∀ x, 0 ≤ x → ∃ r, Examples.classify x = r :=
  Examples.sample_covers

theorem probe_example_one_point :
    Adjacent 0 Examples.samplePieces 4 ∧ adjacentB 0 Examples.samplePieces 4 = true :=
  ⟨Examples.sample_adjacent, Examples.sample_adjacentB⟩

theorem probe_example_hole :
    ¬ Adjacent 0 Examples.holePieces 4 ∧ adjacentB 0 Examples.holePieces 4 = false :=
  ⟨Examples.hole_not_adjacent, Examples.hole_adjacentB⟩

theorem probe_example_missing_tail :
    ¬ Adjacent 0 Examples.samplePieces 5 ∧ adjacentB 0 Examples.samplePieces 5 = false :=
  ⟨Examples.missing_tail_not_adjacent, Examples.missing_tail_adjacentB⟩

theorem probe_example_wrong_endpoint :
    ¬ Adjacent 0 Examples.wrongEndpointPieces 4 ∧
      adjacentB 0 Examples.wrongEndpointPieces 4 = false :=
  ⟨Examples.wrong_endpoint_not_adjacent, Examples.wrong_endpoint_adjacentB⟩

theorem probe_example_wrong_tail_reason :
    ¬ Sound (fun r x => Examples.classify x = r) 4 Examples.samplePieces .small :=
  Examples.wrong_tail_reason_unsound

theorem probe_example_nested : ∀ x y : ℕ, x ≤ y → x + 2 * y ≠ 1 :=
  fun x y h => Examples.nested_covers x (Nat.zero_le x) y h

theorem probe_example_nested_bad :
    ¬ NestReason Examples.low Examples.WhyP Examples.badInner 1 ∧
      ¬ NestReason Examples.low Examples.WhyP Examples.holeInner 1 :=
  ⟨Examples.bad_inner_rejected, Examples.hole_inner_rejected⟩

#print axioms probe_covers
#print axioms probe_covers_imp
#print axioms probe_covers_located
#print axioms probe_adjacentB_iff
#print axioms probe_covers_nested
#print axioms probe_covers_nested_imp
#print axioms probe_example_covers
#print axioms probe_example_one_point
#print axioms probe_example_hole
#print axioms probe_example_missing_tail
#print axioms probe_example_wrong_endpoint
#print axioms probe_example_wrong_tail_reason
#print axioms probe_example_nested
#print axioms probe_example_nested_bad

end FloorStudy.IntervalCover.Probe
