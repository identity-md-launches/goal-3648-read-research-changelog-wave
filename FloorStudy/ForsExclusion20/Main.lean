import FloorStudy.ForsExclusion20.Pairs
import FloorStudy.ForsExclusion20.Tails

namespace FloorStudy.ForsExclusion20

open ForsBounds ForsRows20

/-- The q20 lower bound for FORS+C under the study's admissibility predicate. -/
theorem gas_floor (d u k a z w l s : ℕ) (ha : ForsAdmissible 20 d u k a z w l s) :
    147693 ≤ trackGas (forsBytes d u k a l) (forsVerifier d u k a w l s) := by
  by_contra hn
  have hg : StrictGas 20 (forsBytes d u k a l) (forsVerifier d u k a w l s) :=
    Nat.lt_of_not_ge hn
  obtain ⟨hD, hU, _, _⟩ := search_bounds ha hg
  have adm := ha
  obtain ⟨hd, hu, hk, _, _, _, _, _, _, _, _, secure⟩ := ha
  by_cases h : k = 1
  · subst k
    exact k1_reject (strict20_height_le_84 adm hg) (z_le_22 adm) secure
  · obtain ⟨i, hi⟩ := covered_terminal adm hg (by omega) (pairs_covered hd hD hu hU)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
    exact terminal_reject i adm hg

end FloorStudy.ForsExclusion20
