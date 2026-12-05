import FloorStudy.PorsExclusion20.Reasons

namespace FloorStudy.PorsExclusion20

/-- The signer-only geometry rows, in the q20 certificate order. -/
def signRows : List (ℕ × ℕ) := [
  (2, 21),
  (3, 21),
  (4, 20),
  (4, 21),
  (5, 20),
  (5, 21),
  (6, 20),
  (6, 21),
  (7, 19),
  (7, 20),
  (7, 21),
  (8, 19),
  (8, 20),
  (8, 21),
  (9, 19),
  (9, 20),
  (9, 21),
  (10, 19),
  (10, 20),
  (10, 21),
  (11, 19),
  (11, 20),
  (11, 21),
  (12, 19),
  (12, 20),
  (13, 18),
  (13, 19)
]

theorem signRows_checked :
    signRows.all (fun r => decide (10000000 < minSigning 1 1 r.1 r.2)) = true := by
  decide +kernel

theorem sign_row_reject {d u k a w l s m : ℕ} (hr : (k,a) ∈ signRows) :
    ¬ FloorStudy.PorsAdmissible 20 d u k a w l s m := by
  have hf : 10000000 < minSigning 1 1 k a :=
    of_decide_eq_true (List.all_eq_true.mp signRows_checked (k,a) hr)
  exact sign_corner_reject hf

end FloorStudy.PorsExclusion20
