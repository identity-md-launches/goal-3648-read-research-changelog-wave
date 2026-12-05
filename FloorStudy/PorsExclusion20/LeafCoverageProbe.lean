import FloorStudy.PorsExclusion20.LeafCoverage

namespace FloorStudy.PorsExclusion20

theorem probe_reaches_leaf {d u k a w l s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hg : PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s)) :
    ∃ r ∈ leafRows,
      r.key = (k,a,d,u,l,w,PorsBounds.deficit w l s) :=
  reaches_leaf ha hg

#print axioms probe_reaches_leaf

end FloorStudy.PorsExclusion20
