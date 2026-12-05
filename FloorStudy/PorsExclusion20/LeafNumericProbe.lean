import FloorStudy.PorsExclusion20.LeafNumeric

namespace FloorStudy.PorsExclusion20

theorem probe_leafRows_numeric :
    leafRows.all (fun r => decide r.NumericValid) = true :=
  leafRows_numeric

#print axioms probe_leafRows_numeric

end FloorStudy.PorsExclusion20
