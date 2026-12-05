import FloorStudy.ByteProfiles.Main
import FloorStudy.GasWitness16.Main

namespace FloorStudy.Profiles16

/-- The gas witness is an upper bound; byte minimality is unconditional in the model. -/
theorem result :
    Feasible 16 2792 449 9698479 ∧ trackGas 2792 449 = 167987 ∧
    IsLeast {B : ℕ | ∃ H T, Feasible 16 B H T} 2792 ∧
    Feasible 16 3188 208 9980271 ∧ trackGas 3188 208 = 127520 :=
  ⟨ByteProfiles.byte_profile_16.1, ByteProfiles.byte_profile_16.2.1,
   ByteProfiles.byte_profile_16.2.2, GasWitness16.gas_profile_16.1,
   GasWitness16.gas_profile_16.2⟩

end FloorStudy.Profiles16
