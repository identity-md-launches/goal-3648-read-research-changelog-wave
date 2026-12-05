import FloorStudy.PorsExclusion20.GasRows

namespace FloorStudy.PorsExclusion20

theorem probe_gas_row {d u k a w l s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hr : (k,a) ∈ gasRows) :
    ¬ PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s) :=
  gas_row_reject ha hr

#print axioms probe_gas_row

end FloorStudy.PorsExclusion20
