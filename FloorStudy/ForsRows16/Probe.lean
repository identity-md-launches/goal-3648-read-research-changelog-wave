import FloorStudy.ForsRows16.Main

namespace FloorStudy.ForsRows16
open FloorStudy.ForsRiskBounds

theorem probe_corner (i : Fin 220) :
    CornerCertificate (2^512) 16
      (cornerAt i).h (cornerAt i).m (cornerAt i).a (cornerAt i).z (cornerAt i).low :=
  corner_valid i

theorem probe_corner_reject (i : Fin 220) (h k a z : ℕ)
    (hk : 0 < k) (hh : h ≤ (cornerAt i).h) (hm : k-1 ≤ (cornerAt i).m)
    (ha : a ≤ (cornerAt i).a) (hz : z ≤ (cornerAt i).z) :
    ¬ (exactRisk (2^16) h k a * 2^128 ≤ (2:ℚ)^z) :=
  corner_reject i hk hh hm ha hz

theorem probe_terminal_certificate :
    TerminalCertificate (2^512) 16 15 9 16 17
      0x15f111fbf37c34aa632c82f7af345802bf8b086b830584482c9691911347e9d7712a5b47fdaac86202bb5f6be8bf7a429bf49
      0x15f111fbf37c34aa632c82f7af345802bf8b086b830584482c9691911347e9d7712a5b47fdaac86202bb5f6be8bf7a45dbd1a :=
  terminal_valid

theorem probe_terminal (z : ℕ) (hz : 16 ≤ z) :
    (exactRisk (2^16) 15 9 16 * 2^128 ≤ (2:ℚ)^z) ↔ 17 ≤ z :=
  terminal_least_z z hz

theorem probe_k1_exact (h a : ℕ) : exactRisk (2^16) h 1 a = 1 :=
  k1_exact_risk h a

theorem probe_k1_reject (h a z : ℕ) (hz : z < 128) :
    ¬ (exactRisk (2^16) h 1 a * 2^128 ≤ (2:ℚ)^z) :=
  FloorStudy.ForsRows16.k1_reject hz

#print axioms probe_corner
#print axioms probe_corner_reject
#print axioms probe_terminal_certificate
#print axioms probe_terminal
#print axioms probe_k1_exact
#print axioms probe_k1_reject

end FloorStudy.ForsRows16
