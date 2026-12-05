import FloorStudy.PorsExclusion20.PairData

namespace FloorStudy.PorsExclusion20

theorem probe_pairRows_cover : pairRows.map (fun r => (r.k,r.a)) = pairDomain :=
  pairRows_cover

theorem probe_pairRows_split :
    (pairRows.filter (fun r => r.reason == 4)).map (fun r => (r.k,r.a,r.height)) =
      certificateSplitRows :=
  pairRows_split

#print axioms probe_pairRows_cover
#print axioms probe_pairRows_split

end FloorStudy.PorsExclusion20
