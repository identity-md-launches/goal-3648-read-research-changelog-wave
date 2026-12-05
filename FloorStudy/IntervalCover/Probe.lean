import FloorStudy.IntervalCover.Cover
import FloorStudy.IntervalCover.Examples

/-!
# Typed probe for `FloorStudy.IntervalCover`

Independently restates the coverage proposition and discharges it using the
exported `FloorStudy.IntervalCover.covers` declaration, then prints the
proof's axioms. `FloorStudy.IntervalCover.Examples` is imported (and so
elaborated and checked for `sorry`-freedom) purely to exercise the positive
and failing examples; none of its declarations are probe theorems, so none
need an axiom report here.
-/

namespace FloorStudy.IntervalCover

theorem probe_covers {α : Type} (P : α → ℕ → Prop) (l : List (Piece α))
    (s tailLo : ℕ) (tailReason : α) (hadj : Adjacent s l tailLo)
    (hsound : Sound P tailLo l tailReason) :
    ∀ x, s ≤ x → ∃ reason, P reason x :=
  covers P l s tailLo tailReason hadj hsound

#print axioms probe_covers

end FloorStudy.IntervalCover
