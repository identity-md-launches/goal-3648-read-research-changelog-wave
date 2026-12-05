import FloorStudy.PorsExclusion20.LeafSchema

namespace FloorStudy.PorsExclusion20

open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd
open _root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85

/-- The study's ratio test with its WOTS work and Octopus count supplied by
kernel-evaluable, proven-equivalent arithmetic. -/
def fastGas (d u w l att : ℕ) : ℕ :=
  42 * (d * (2^u * (l*w + 2) - 1 + att)) +
    (TermPors.th l - 42) * (d * 2^u)

def fastAccept (d u k a w l att j : ℕ) : Prop :=
  0 < OctopusCounts.fastCount k a j ∧
  100 * (fastGas d u w l att + 42 * (3 * (k*2^a) - 1) +
    96 * OctopusCounts.fastAttempts k a j) <
  111 * (fastGas d u w l att + 42 * (k-1) * (3*2^a-1) +
    TermPors.th (k-1) + 96*2^a)

instance (d u k a w l att j : ℕ) : Decidable (fastAccept d u k a w l att j) := by
  unfold fastAccept
  infer_instance

theorem accepts_iff_fast {d u k a w l s att j : ℕ}
    (hatt : PorsRadix.attempts w l s = att) :
    PorsBounds.acc d u k a w l s j ↔ fastAccept d u k a w l att j := by
  unfold PorsBounds.acc PorsModel.accepts fastAccept fastGas TermPors.gas
  unfold FloorStudy.porsTree
  rw [hatt, OctopusCounts.cost_eq_fast]
  simp only [OctopusCounts.fastCount_eq_count]

/-- The chooser cannot stop below `M` if every earlier cutoff fails the
study's acceptance test. -/
theorem chosen_ge {d u k a w l s m M : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hM : M ≤ PorsBounds.start k a + 19)
    (hnone : ∀ j, PorsBounds.start k a ≤ j → j < M →
      ¬ PorsBounds.acc d u k a w l s j) : M ≤ m := by
  by_contra hn
  have hm : m < M := by omega
  rcases PorsBounds.accepts_or_fallback ha with hacc | hfall
  · exact hnone m (PorsBounds.choice_window ha).1 hm hacc
  · omega

end FloorStudy.PorsExclusion20
