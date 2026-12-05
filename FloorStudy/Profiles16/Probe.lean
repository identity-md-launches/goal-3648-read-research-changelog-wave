import FloorStudy.Profiles16.Main

namespace FloorStudy.Profiles16.Probe

theorem selected :
    FloorStudy.Feasible 16 2792 449 9698479 ∧
    FloorStudy.trackGas 2792 449 = 167987 ∧
    IsLeast {B : ℕ | ∃ H T, FloorStudy.Feasible 16 B H T} 2792 ∧
    FloorStudy.Feasible 16 3188 208 9980271 ∧
    FloorStudy.trackGas 3188 208 = 127520 := FloorStudy.Profiles16.result

#print axioms selected
end FloorStudy.Profiles16.Probe
