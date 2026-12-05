import FloorStudy.PorsExclusion16.Reasons

namespace FloorStudy.PorsExclusion16

/-- The signer-only geometry rows, in the order generated from the pinned q16 certificate. -/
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
  (10, 20)
]

theorem signRows_checked :
    signRows.all (fun r => decide (10000000 < minSigning 1 1 r.1 r.2)) = true := by
  decide +kernel

theorem sign_row_reject {d u k a w l s m : ℕ} (hr : (k,a) ∈ signRows) :
    ¬ FloorStudy.PorsAdmissible 16 d u k a w l s m := by
  have hf : 10000000 < minSigning 1 1 k a :=
    of_decide_eq_true (List.all_eq_true.mp signRows_checked (k,a) hr)
  exact sign_corner_reject hf

end FloorStudy.PorsExclusion16
