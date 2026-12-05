import FloorStudy.ForsExclusion16.Main

/-! Typed probe: restates the required proposition independently and elaborates it
with the exported declaration `FloorStudy.ForsExclusion16.fors_gas_floor_16`. -/

namespace FloorStudy.ForsExclusion16.Probe

theorem probe_fors_exclusion16 : ∀ d u k a z w l s,
    FloorStudy.ForsAdmissible 16 d u k a z w l s →
      127520 ≤ FloorStudy.trackGas (FloorStudy.forsBytes d u k a l)
        (FloorStudy.forsVerifier d u k a w l s) :=
  FloorStudy.ForsExclusion16.fors_gas_floor_16

theorem probe_covered : FloorStudy.ForsExclusion16.covered = true :=
  FloorStudy.ForsExclusion16.covered_true

#print axioms probe_fors_exclusion16
#print axioms probe_covered

end FloorStudy.ForsExclusion16.Probe
