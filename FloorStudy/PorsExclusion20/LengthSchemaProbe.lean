import FloorStudy.PorsExclusion20.LengthSchema

namespace FloorStudy.PorsExclusion20

theorem probe_length_row_sound (r : LengthRow) {w s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 r.d r.u r.k r.a w r.length s m)
    (hg : PorsBounds.StrictGas 20
      (FloorStudy.porsBytes r.d r.u r.k m r.length)
      (FloorStudy.porsVerifier r.d r.u r.k m w r.length s))
    (hv : r.Valid) : r.kind = 1 :=
  length_row_sound r ha hg hv

#print axioms probe_length_row_sound

end FloorStudy.PorsExclusion20
