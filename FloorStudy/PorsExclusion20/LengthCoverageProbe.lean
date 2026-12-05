import FloorStudy.PorsExclusion20.LengthCoverage

namespace FloorStudy.PorsExclusion20

theorem probe_reaches_radix_length {d u k a w l s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hg : PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s)) :
    ∃ r ∈ lengthRows, r.key = (k,a,d,u,l) ∧ r.kind = 1 :=
  reaches_radix_length ha hg

#print axioms probe_reaches_radix_length

end FloorStudy.PorsExclusion20
