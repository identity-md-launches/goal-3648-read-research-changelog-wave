import FloorStudy.ByteProfiles.Main

namespace FloorStudy.ByteProfiles

theorem probe_byte_profile_16 :
    FloorStudy.Feasible 16 2792 449 9698479 ∧ FloorStudy.trackGas 2792 449 = 167987 ∧
      IsLeast {B : ℕ | ∃ H T, FloorStudy.Feasible 16 B H T} 2792 :=
  byte_profile_16

theorem probe_byte_profile_20 :
    FloorStudy.Feasible 20 3000 450 9903881 ∧ FloorStudy.trackGas 3000 450 = 171509 ∧
      IsLeast {B : ℕ | ∃ H T, FloorStudy.Feasible 20 B H T} 3000 :=
  byte_profile_20

#print axioms probe_byte_profile_16
#print axioms probe_byte_profile_20

end FloorStudy.ByteProfiles
