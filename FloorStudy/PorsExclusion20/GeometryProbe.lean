import FloorStudy.PorsExclusion20.Geometry

namespace FloorStudy.PorsExclusion20

theorem probe_reaches_length_shape {d u k a w l s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hg : PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s)) :
    (k,a,d,u) ∈ lengthShapes :=
  reaches_length_shape ha hg

#print axioms probe_reaches_length_shape

end FloorStudy.PorsExclusion20
