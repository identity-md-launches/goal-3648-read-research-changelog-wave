import FloorStudy.PorsExclusion20.LengthReasons

namespace FloorStudy.PorsExclusion20

theorem probe_deficit_lt {d u k a w l s m D₀ : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hg : PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s))
    (hf : 147693 ≤ gasAt d u k a l D₀) :
    PorsBounds.deficit w l s < D₀ :=
  deficit_lt_of_gas_fail ha hg hf

theorem probe_min_radix {d u k a w l s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hg : PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s)) :
    minRadix l ≤ w :=
  admissible_min_radix ha hg

#print axioms probe_deficit_lt
#print axioms probe_min_radix

end FloorStudy.PorsExclusion20
