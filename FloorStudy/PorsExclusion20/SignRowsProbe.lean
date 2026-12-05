import FloorStudy.PorsExclusion20.SignRows

namespace FloorStudy.PorsExclusion20

theorem probe_sign_row {d u k a w l s m : ℕ} (hr : (k,a) ∈ signRows) :
    ¬ FloorStudy.PorsAdmissible 20 d u k a w l s m :=
  sign_row_reject hr

#print axioms probe_sign_row

end FloorStudy.PorsExclusion20
