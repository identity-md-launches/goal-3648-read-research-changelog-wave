import FloorStudy.PorsExclusion20.LengthHigh

namespace FloorStudy.PorsExclusion20

theorem probe_lengthHigh_checked :
    lengthHighRows.all (fun r => decide r.Valid) = true :=
  lengthHighRows_checked

#print axioms probe_lengthHigh_checked

end FloorStudy.PorsExclusion20
