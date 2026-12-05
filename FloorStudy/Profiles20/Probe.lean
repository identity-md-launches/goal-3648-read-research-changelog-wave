import FloorStudy.Profiles20.Main

namespace FloorStudy.Profiles20.Probe

-- Restate the complete proposition independently of the selected theorem.
theorem probe_result :
    FloorStudy.Feasible 20 3000 450 9903881 ∧
    FloorStudy.trackGas 3000 450 = 171509 ∧
    FloorStudy.Feasible 20 3672 272 8717353 ∧
    FloorStudy.trackGas 3672 272 = 147693 ∧
    IsLeast {B : ℕ | ∃ H T, FloorStudy.Feasible 20 B H T} 3000 :=
  FloorStudy.Profiles20.result

#print axioms probe_result

end FloorStudy.Profiles20.Probe
