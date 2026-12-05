import FloorStudy.ByteProfiles.Main

namespace FloorStudy.ByteProfiles

theorem probe_byte_witness_16 : FloorStudy.PorsAdmissible 16 2 12 9 13 24 28 480 83 :=
  byte_witness_16

theorem probe_byte_witness_20 : FloorStudy.PorsAdmissible 20 2 12 8 16 22 29 450 95 :=
  byte_witness_20

theorem probe_byte_profile_16 :
    FloorStudy.Feasible 16 2792 449 9698479 ∧ FloorStudy.trackGas 2792 449 = 167987 ∧
      IsLeast {B : ℕ | ∃ H T, FloorStudy.Feasible 16 B H T} 2792 :=
  byte_profile_16

theorem probe_byte_profile_20 :
    FloorStudy.Feasible 20 3000 450 9903881 ∧ FloorStudy.trackGas 3000 450 = 171509 ∧
      IsLeast {B : ℕ | ∃ H T, FloorStudy.Feasible 20 B H T} 3000 :=
  byte_profile_20

#print axioms probe_byte_witness_16
#print axioms probe_byte_witness_20
#print axioms probe_byte_profile_16
#print axioms probe_byte_profile_20

end FloorStudy.ByteProfiles
