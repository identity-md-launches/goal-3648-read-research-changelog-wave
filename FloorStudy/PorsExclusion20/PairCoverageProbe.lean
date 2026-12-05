import FloorStudy.PorsExclusion20.PairCoverage

namespace FloorStudy.PorsExclusion20

theorem probe_reaches_risk_or_split {d u k a w l s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hg : PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s)) :
    ∃ r ∈ pairRows, r.k = k ∧ r.a = a ∧ (r.reason = 3 ∨ r.reason = 4) :=
  reaches_risk_or_split ha hg

#print axioms probe_reaches_risk_or_split

end FloorStudy.PorsExclusion20
