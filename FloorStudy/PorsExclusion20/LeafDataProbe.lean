import FloorStudy.PorsExclusion20.LeafData

namespace FloorStudy.PorsExclusion20

theorem probe_leafRows_cover : leafRows.map LeafRow.key = possibleLeafKeys :=
  leafRows_cover

#print axioms probe_leafRows_cover

end FloorStudy.PorsExclusion20
