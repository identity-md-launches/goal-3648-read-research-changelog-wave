import FloorStudy.PorsBounds.Main
import FloorStudy.OctopusCounts.Fast

namespace FloorStudy.PorsExclusion16

open PorsBounds
open FloorStudy.OctopusCounts

/-- The 113 empty-start geometry rows, in the order generated from the pinned q16 certificate. -/
def emptyRows : List (ℕ × ℕ) := [
  (1, 1),
  (1, 2),
  (1, 3),
  (1, 4),
  (1, 5),
  (1, 6),
  (1, 7),
  (1, 8),
  (1, 9),
  (1, 10),
  (1, 11),
  (1, 12),
  (1, 13),
  (1, 14),
  (1, 15),
  (1, 16),
  (1, 17),
  (1, 18),
  (1, 19),
  (1, 20),
  (1, 21),
  (2, 1),
  (2, 2),
  (2, 3),
  (2, 4),
  (2, 5),
  (2, 6),
  (2, 7),
  (2, 8),
  (2, 9),
  (2, 10),
  (2, 11),
  (2, 12),
  (2, 13),
  (2, 14),
  (2, 15),
  (2, 16),
  (2, 17),
  (2, 18),
  (2, 19),
  (2, 20),
  (3, 1),
  (3, 2),
  (3, 3),
  (3, 4),
  (3, 5),
  (3, 6),
  (3, 7),
  (3, 8),
  (3, 9),
  (3, 10),
  (3, 11),
  (3, 12),
  (3, 13),
  (3, 14),
  (3, 15),
  (3, 16),
  (3, 17),
  (3, 18),
  (3, 19),
  (3, 20),
  (4, 1),
  (4, 2),
  (4, 3),
  (4, 4),
  (4, 5),
  (4, 6),
  (4, 7),
  (4, 8),
  (4, 9),
  (4, 10),
  (5, 1),
  (5, 2),
  (5, 3),
  (5, 4),
  (5, 5),
  (5, 6),
  (5, 7),
  (6, 1),
  (6, 2),
  (6, 3),
  (6, 4),
  (6, 5),
  (7, 1),
  (7, 2),
  (7, 3),
  (7, 4),
  (8, 1),
  (8, 2),
  (8, 3),
  (9, 1),
  (9, 2),
  (9, 3),
  (10, 1),
  (10, 2),
  (11, 1),
  (11, 2),
  (12, 1),
  (12, 2),
  (13, 1),
  (13, 2),
  (14, 1),
  (15, 1),
  (16, 1),
  (17, 1),
  (18, 1),
  (19, 1),
  (20, 1),
  (21, 1),
  (22, 1),
  (23, 1),
  (24, 1),
  (25, 1)
]

/-- The fast count is proved equal to the exact model count in OctopusCounts.Fast. -/
theorem empty_row_reject {p d u k a w l s m : ℕ}
    (hr : (k,a) ∈ emptyRows)
    (hc : emptyRows.all (fun r => decide (fastCount r.1 r.2 (start r.1 r.2) = 0)) = true) :
    ¬ FloorStudy.PorsAdmissible p d u k a w l s m := by
  have hz : fastCount k a (start k a) = 0 :=
    of_decide_eq_true (List.all_eq_true.mp hc (k,a) hr)
  apply PorsBounds.start_empty
  exact (fastCount_eq_count k a (start k a)).symm.trans hz

set_option maxRecDepth 100000 in
theorem emptyRows_checked :
    emptyRows.all (fun r => decide (fastCount r.1 r.2 (start r.1 r.2) = 0)) = true := by
  decide +kernel

end FloorStudy.PorsExclusion16
