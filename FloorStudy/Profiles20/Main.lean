import FloorStudy.ByteProfiles.Main
import FloorStudy.GasWitness20.Main

namespace FloorStudy.Profiles20

/-- Exact p=20 byte minimum and an attained gas upper bound, independent of
    universal gas exclusions. This characterizes the study predicate only. -/
theorem result :
    Feasible 20 3000 450 9903881 ∧
    trackGas 3000 450 = 171509 ∧
    Feasible 20 3672 272 8717353 ∧
    trackGas 3672 272 = 147693 ∧
    IsLeast {B : ℕ | ∃ H T, Feasible 20 B H T} 3000 := by
  obtain ⟨byteFeasible, byteGas, byteLeast⟩ := ByteProfiles.byte_profile_20
  obtain ⟨gasFeasible, gasGas⟩ := GasWitness20.gas_profile_20
  exact ⟨byteFeasible, byteGas, gasFeasible, gasGas, byteLeast⟩

end FloorStudy.Profiles20
