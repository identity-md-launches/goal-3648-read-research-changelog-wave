import FloorStudy.PorsExclusion20.Radices

namespace FloorStudy.PorsExclusion20

theorem probe_minRadix_bounds {l : ℕ} (hl : 19 ≤ l) (hL : l ≤ 226) :
    (minRadix l - 1)^l < 2^128 ∧ 2^128 ≤ (minRadix l)^l :=
  minRadix_bounds hl hL

#print axioms probe_minRadix_bounds

end FloorStudy.PorsExclusion20
