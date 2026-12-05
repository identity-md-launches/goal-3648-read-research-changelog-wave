import FloorStudy.PorsExclusion20.RadixData

namespace FloorStudy.PorsExclusion20

theorem probe_radixRows_checked : radixRows.all (fun r => decide r.Valid) = true :=
  radixRows_checked

theorem probe_radixRows_match :
    ((lengthRows.filter (fun r => r.kind == 1)).map
      (fun r => (r.key,r.maxDeficit))) =
    (radixRows.map (fun r => (r.key,r.maxDeficit))) :=
  radixRows_match

#print axioms probe_radixRows_checked
#print axioms probe_radixRows_match

end FloorStudy.PorsExclusion20
