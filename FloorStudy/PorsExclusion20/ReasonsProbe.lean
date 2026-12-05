import FloorStudy.PorsExclusion20.Reasons

namespace FloorStudy.PorsExclusion20

theorem probe_sign_reject {d u k a w l s m : ℕ}
    (hf : 10000000 < minSigning d u k a) :
    ¬ FloorStudy.PorsAdmissible 20 d u k a w l s m :=
  sign_reject hf

theorem probe_gas_reject {d u k a w l s m d₀ u₀ k₀ a₀ l₀ : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hd : d₀ ≤ d) (hu : u₀ ≤ u) (hk : k₀ ≤ k)
    (hA : a₀ ≤ a) (hl : l₀ ≤ l)
    (hf : 147693 ≤ gasBase d₀ u₀ k₀ a₀ l₀) :
    ¬ PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s) :=
  gas_reject ha hd hu hk hA hl hf

theorem probe_risk_reject {d u k a w l s m H : ℕ}
    (hh : d*u ≤ H) (hc : RiskLower20.covered H k a = true) :
    ¬ FloorStudy.PorsAdmissible 20 d u k a w l s m :=
  risk_reject hh hc

theorem probe_radix_reject {d u k a w l s m Dx W : ℕ}
    (hW : W ≤ w) (hD : PorsBounds.deficit w l s ≤ Dx)
    (hf : 10000000 < PorsBounds.slb d u k a l ((Dx + (l - 1)).choose (l - 1)) W) :
    ¬ FloorStudy.PorsAdmissible 20 d u k a w l s m :=
  radix_reject hW hD hf

#print axioms probe_sign_reject
#print axioms probe_gas_reject
#print axioms probe_risk_reject
#print axioms probe_radix_reject

end FloorStudy.PorsExclusion20
