import FloorStudy.ForsRows20.Main

namespace FloorStudy.ForsRows20

open ForsRiskBounds

theorem probe_corner_checked (i : Fin 264) :
    CornerCertificate (2^512) 20 (corner i).h (corner i).m (corner i).a
      (corner i).z (corner i).low :=
  corner_checked i

theorem probe_terminal_checked (i : Fin 25) :
    TerminalCertificate (2^512) 20 ((terminal i).d * (terminal i).u) (terminal i).k
      (terminal i).a (terminal i).z (terminal i).low (terminal i).high :=
  terminal_checked i

theorem probe_corner_reject (i : Fin 264) {h k a z : ℕ}
    (hk : 0 < k) (hh : h ≤ (corner i).h) (hm : k - 1 ≤ (corner i).m)
    (ha : a ≤ (corner i).a) (hz : z ≤ (corner i).z) :
    ¬ Secure 20 h k a z :=
  corner_reject i hk hh hm ha hz

theorem probe_terminal_least_z (i : Fin 25) (t : ℕ) (ht : (terminal i).a ≤ t) :
    Secure 20 ((terminal i).d * (terminal i).u) (terminal i).k (terminal i).a t ↔
      (terminal i).z ≤ t :=
  terminal_least_z i t ht

theorem probe_k1_reject {h a z : ℕ} (hh : h ≤ 84) (hz : z ≤ 22) :
    ¬ Secure 20 h 1 a z :=
  k1_reject hh hz

#print axioms probe_corner_checked
#print axioms probe_terminal_checked
#print axioms probe_corner_reject
#print axioms probe_terminal_least_z
#print axioms probe_k1_reject

end FloorStudy.ForsRows20
