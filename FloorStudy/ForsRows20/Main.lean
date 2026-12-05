import FloorStudy.ForsRows20.Corners0
import FloorStudy.ForsRows20.Corners1
import FloorStudy.ForsRows20.Corners2
import FloorStudy.ForsRows20.Corners3
import FloorStudy.ForsRows20.Corners4
import FloorStudy.ForsRows20.Corners5
import FloorStudy.ForsRows20.Terminals

namespace FloorStudy.ForsRows20

open ForsRiskBounds

/-- Corners in the zero-based order of `risk_corners` in q20.json. -/
def corners : List Corner :=
  corners0 ++ corners1 ++ corners2 ++ corners3 ++ corners4 ++ corners5

theorem corners_length : corners.length = 264 := by decide +kernel

theorem terminals_length : terminals.length = 25 := by decide +kernel

def corner (i : Fin 264) : Corner :=
  corners[i.val]'(corners_length.symm ▸ i.isLt)

def terminal (i : Fin 25) : Terminal :=
  terminals[i.val]'(terminals_length.symm ▸ i.isLt)

theorem corner_checked (i : Fin 264) : (corner i).Checked := by
  have hr := List.getElem_mem (l := corners) (n := i.val)
    (corners_length.symm ▸ i.isLt)
  change corner i ∈ corners at hr
  simp only [corners, List.mem_append] at hr
  rcases hr with (((((h0 | h1) | h2) | h3) | h4) | h5)
  · exact corners0_checked _ h0
  · exact corners1_checked _ h1
  · exact corners2_checked _ h2
  · exact corners3_checked _ h3
  · exact corners4_checked _ h4
  · exact corners5_checked _ h5

theorem terminal_checked (i : Fin 25) : (terminal i).Checked :=
  terminals_checked _ (List.getElem_mem _)

/-- A corner strictly rejects each point it dominates in `(h, k - 1, a, z)`. -/
theorem corner_reject (i : Fin 264) {h k a z : ℕ}
    (hk : 0 < k) (hh : h ≤ (corner i).h) (hm : k - 1 ≤ (corner i).m)
    (ha : a ≤ (corner i).a) (hz : z ≤ (corner i).z) :
    ¬ Secure 20 h k a z :=
  corner_certificate (corner_checked i) hk hh hm ha hz

/-- Security holds at and above the recorded least exponent among exponents `t ≥ a`. -/
theorem terminal_least_z (i : Fin 25) (t : ℕ) (ht : (terminal i).a ≤ t) :
    Secure 20 ((terminal i).d * (terminal i).u) (terminal i).k (terminal i).a t ↔
      (terminal i).z ≤ t :=
  terminal_certificate (terminal_checked i) t ht

/-- The separate k=1 bound rejects using the exact model predicate. -/
theorem k1_reject {h a z : ℕ} (hh : h ≤ 84) (hz : z ≤ 22) :
    ¬ Secure 20 h 1 a z :=
  ForsRiskBounds.k1_reject (by omega)

end FloorStudy.ForsRows20
