import FloorStudy.ForsExclusion20.Main

namespace FloorStudy.ForsExclusion20

theorem probe_gas_floor :
    ∀ d u k a z w l s,
      FloorStudy.ForsAdmissible 20 d u k a z w l s →
      147693 ≤ FloorStudy.trackGas (FloorStudy.forsBytes d u k a l)
        (FloorStudy.forsVerifier d u k a w l s) :=
  gas_floor

#print axioms probe_gas_floor

end FloorStudy.ForsExclusion20
