import FloorStudy.PorsExclusion20.RadixCoverage
import FloorStudy.WordCounts.Main

namespace FloorStudy.PorsExclusion20

open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd

/-- A remaining deficit leaf. `kind = 0` is rejected by exact WOTS work;
`kind = 1` requires the modeled Octopus chooser. -/
structure LeafRow where
  k : ℕ
  a : ℕ
  d : ℕ
  u : ℕ
  length : ℕ
  radix : ℕ
  deficit : ℕ
  kind : ℕ
  chosen : ℕ
  attempts : ℕ
  deriving DecidableEq

def LeafRow.key (r : LeafRow) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (r.k, r.a, r.d, r.u, r.length, r.radix, r.deficit)

/-- Use the checked packed WOTS coefficient at the complementary digit sum. -/
theorem attempts_eq_of_deficit {w l s D t : ℕ}
    (hlive : 0 < Fintype.card (PorsRadix.layer w l s))
    (hD : PorsBounds.deficit w l s = D)
    (hc : WordCounts.ceilAttempts w l D = t) :
    PorsRadix.attempts w l s = t := by
  have hs : s ≤ l*(w-1) := by
    have := PorsBounds.sum_le_of_live hlive
    simpa [Nat.mul_comm] using this
  have hcomp : WordCounts.complement w l s = D := by
    change (w-1)*l-s = D at hD
    change l*(w-1)-s = D
    rw [Nat.mul_comm l (w-1)]
    exact hD
  have hcount := WordCounts.count_complement w l s hs
  rw [hcomp] at hcount
  rw [WordCounts.pors_attempts_eq]
  unfold WordCounts.ceilAttempts at hc ⊢
  rw [hcount]
  exact hc

end FloorStudy.PorsExclusion20
