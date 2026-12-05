import FloorStudy.Model

namespace FloorRelease

theorem trackGas_230 (B : Nat) :
    FloorStudy.trackGas B 230 = max (16 * B + 80784) (40 * B) :=
  FloorStudy.trackGas_230 B

#print axioms trackGas_230

end FloorRelease
