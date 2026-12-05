import FloorStudy.PorsExclusion20.Chooser

namespace FloorStudy.PorsExclusion20

theorem probe_empty_row {p d u k a w l s m : ℕ}
    (hr : (k,a) ∈ emptyRows) :
    ¬ FloorStudy.PorsAdmissible p d u k a w l s m :=
  empty_row_reject hr emptyRows_checked

#print axioms probe_empty_row

end FloorStudy.PorsExclusion20
