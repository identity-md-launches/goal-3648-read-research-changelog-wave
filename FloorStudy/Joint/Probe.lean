import FloorStudy.Joint.Main

/-! Typed probe: independently restates the full conjunction of `FloorStudy.Joint.result`
    and elaborates it against the exported declaration. -/

namespace FloorStudy.Joint.Probe

theorem probe_result :
    (IsLeast {B : ℕ | ∃ H T, FloorStudy.Feasible 16 B H T} 2792 ∧
     IsLeast {g : ℕ | ∃ B H T, FloorStudy.Feasible 16 B H T ∧ g = FloorStudy.trackGas B H} 127520 ∧
     FloorStudy.Feasible 16 2792 449 9698479 ∧ FloorStudy.trackGas 2792 449 = 167987 ∧
     FloorStudy.Feasible 16 3188 208 9980271 ∧ FloorStudy.trackGas 3188 208 = 127520 ∧
     127520 < FloorStudy.trackGas 2792 449 ∧ 2792 < 3188) ∧
    (IsLeast {B : ℕ | ∃ H T, FloorStudy.Feasible 20 B H T} 3000 ∧
     IsLeast {g : ℕ | ∃ B H T, FloorStudy.Feasible 20 B H T ∧ g = FloorStudy.trackGas B H} 147693 ∧
     FloorStudy.Feasible 20 3000 450 9903881 ∧ FloorStudy.trackGas 3000 450 = 171509 ∧
     FloorStudy.Feasible 20 3672 272 8717353 ∧ FloorStudy.trackGas 3672 272 = 147693 ∧
     147693 < FloorStudy.trackGas 3000 450 ∧ 3000 < 3672) :=
  FloorStudy.Joint.result

theorem probe_gas_lower_16 {B H T : ℕ} (h : FloorStudy.Feasible 16 B H T) :
    127520 ≤ FloorStudy.trackGas B H :=
  FloorStudy.Joint.gas_lower_16 h

theorem probe_gas_lower_20 {B H T : ℕ} (h : FloorStudy.Feasible 20 B H T) :
    147693 ≤ FloorStudy.trackGas B H :=
  FloorStudy.Joint.gas_lower_20 h

#print axioms probe_result
#print axioms probe_gas_lower_16
#print axioms probe_gas_lower_20

end FloorStudy.Joint.Probe
