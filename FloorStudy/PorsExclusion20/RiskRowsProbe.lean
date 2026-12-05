import FloorStudy.PorsExclusion20.RiskRows

namespace FloorStudy.PorsExclusion20

theorem probe_certificate_risk {d u k a w l s m H : ℕ}
    (hr : (k,a,H) ∈ certificateRiskRows) (hh : d*u ≤ H) :
    ¬ FloorStudy.PorsAdmissible 20 d u k a w l s m :=
  certificate_risk_reject hr hh

theorem probe_certificate_split_risk {d u k a w l s m h₀ : ℕ}
    (hr : (k,a,h₀) ∈ certificateSplitRows) (hh : d*u < h₀) :
    ¬ FloorStudy.PorsAdmissible 20 d u k a w l s m :=
  certificate_split_risk_reject hr hh

#print axioms probe_certificate_risk
#print axioms probe_certificate_split_risk

end FloorStudy.PorsExclusion20
