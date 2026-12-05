import FloorStudy.PorsExclusion16.ShapeData

namespace FloorStudy.PorsExclusion16

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Enumerate exactly those split shapes for which risk, signer and gas at
length 19 leave a possible strict-gas point. -/
def possibleShapes : List (ℕ × ℕ × ℕ × ℕ) :=
  certificateSplitRows.flatMap fun r =>
    (List.range' 1 9).flatMap fun d =>
      (List.range' 1 15).filterMap fun u =>
        if decide (r.2.2 ≤ d*u ∧ minSigning d u r.1 r.2.1 ≤ 10000000 ∧
            gasBase d u r.1 r.2.1 19 < 127520) then
          some (r.1, r.2.1, d, u)
        else none

/-- This kernel evaluation links the 530 retained shape records to the
certificate's split rows and to the exact model gas calculation. -/
theorem possibleShapes_eq_lengthShapes : possibleShapes = lengthShapes := by
  decide +kernel

end FloorStudy.PorsExclusion16
