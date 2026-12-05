import FloorStudy.PorsExclusion20.LengthMid

namespace FloorStudy.PorsExclusion20

theorem probe_lengthMid_checked :
    lengthMidRows.all (fun r => decide r.Valid) = true :=
  lengthMidRows_checked

#print axioms probe_lengthMid_checked

end FloorStudy.PorsExclusion20
