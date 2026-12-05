import FloorStudy.PorsExclusion20.LengthLow

namespace FloorStudy.PorsExclusion20

theorem probe_lengthLow_checked :
    lengthLowRows.all (fun r => decide r.Valid) = true :=
  lengthLowRows_checked

#print axioms probe_lengthLow_checked

end FloorStudy.PorsExclusion20
