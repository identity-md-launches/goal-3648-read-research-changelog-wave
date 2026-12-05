import FloorStudy.PorsExclusion20.RadixCoverage

namespace FloorStudy.PorsExclusion20

theorem probe_reaches_leaf_interval {d u k a w l s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hg : PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s)) :
    ∃ r ∈ radixRows, r.key = (k,a,d,u,l) ∧ w = r.radix ∧
      r.minExcluded < PorsBounds.deficit w l s ∧
      PorsBounds.deficit w l s ≤ r.maxDeficit :=
  reaches_leaf_interval ha hg

#print axioms probe_reaches_leaf_interval

end FloorStudy.PorsExclusion20
