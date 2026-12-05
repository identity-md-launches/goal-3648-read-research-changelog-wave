import FloorStudy.Model
import FloorStudy.ForsRiskBounds.Interface

namespace FloorStudy.VerifyBase

theorem probe_byte_minima_16 :
    IsLeast {B : ℕ | ∃ H T, FloorStudy.Feasible 16 B H T} 2792 :=
  FloorStudy.byte_minima_16

theorem probe_byte_minima_20 :
    IsLeast {B : ℕ | ∃ H T, FloorStudy.Feasible 20 B H T} 3000 :=
  FloorStudy.byte_minima_20

theorem probe_trackGas_230 (B : ℕ) :
    FloorStudy.trackGas B 230 = max (16 * B + 80784) (40 * B) :=
  FloorStudy.trackGas_230 B

theorem probe_lower_sound {s : ℕ} (hs : 0 < s) (p h k a : ℕ) (hk : 0 < k) :
    FloorStudy.ForsRiskBounds.lower s p h k a ≤
      (s : ℚ) * _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.risk (2^p) h k a :=
  FloorStudy.ForsRiskBounds.lower_sound hs p h k a hk

#print axioms probe_byte_minima_16
#print axioms probe_byte_minima_20
#print axioms probe_trackGas_230
#print axioms probe_lower_sound

end FloorStudy.VerifyBase
