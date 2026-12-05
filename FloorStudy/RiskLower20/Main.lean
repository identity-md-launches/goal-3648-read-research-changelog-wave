import FloorStudy.RiskLower20.Data

/-! Consumer interface for the q20 PORS+FP risk rejections. -/

namespace FloorStudy.RiskLower20
set_option maxRecDepth 65536
open _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa

/-- Some kernel-checked group root dominates (h,k,a). -/
def covered (h k a : ℕ) : Bool := groups.any (fun g => dominates g.top (h,k,a))

theorem covered_sound {h k a : ℕ} (hk : 0 < k) (hv : covered h k a = true) :
    1/(2:ℚ)^128 < PorsOrder.expectation 20 h k a := by
  obtain ⟨g, hg, hd⟩ := List.any_eq_true.mp hv
  have hvalid := Bool.and_eq_true_iff.mp (List.all_eq_true.mp groups_valid g hg)
  exact dominated_rejection g.top (h,k,a) hk hvalid.1 hd

/-- Transfer from a covered endpoint to every lower height (`risk_antitone`). -/
theorem covered_height {h H k a : ℕ} (hk : 0 < k) (hh : h ≤ H) (hv : covered H k a = true) :
    1/(2:ℚ)^128 < PorsOrder.expectation 20 h k a :=
  (covered_sound hk hv).trans_le (PorsOrder.risk_antitone 20 h H k k a a hk hh le_rfl le_rfl)

/-- All distinct certificate endpoints, as grouped. -/
def endpoints : List Endpoint := groups.flatMap Group.members

theorem endpoint_sound (e : Endpoint) (hm : e ∈ endpoints) (hk : 0 < e.2.1) :
    1/(2:ℚ)^128 < PorsOrder.expectation 20 e.1 e.2.1 e.2.2 := by
  obtain ⟨g,hg,hr⟩ := List.mem_flatMap.mp hm
  exact group_sound g (List.all_eq_true.mp groups_valid g hg) e hr hk

def riskCovered : Bool := riskRows.all (fun r => covered r.2.2 r.1 r.2.1)
def splitCovered : Bool := splitRows.all (fun r => covered (r.2.2 - 1) r.1 r.2.1)

theorem riskCovered_true : riskCovered = true := by decide +kernel
theorem splitCovered_true : splitCovered = true := by decide +kernel

/-- Certificate row `[k,a,"risk",H]`: every height h ≤ H fails the study predicate. -/
theorem risk_row_sound {k a H h : ℕ} (hm : (k,a,H) ∈ riskRows) (hk : 0 < k) (hh : h ≤ H) :
    1/(2:ℚ)^128 < PorsOrder.expectation 20 h k a :=
  covered_height (H := H) hk hh (List.all_eq_true.mp riskCovered_true (k,a,H) hm)

/-- Certificate row `[k,a,"split",h0,…]` (h0 ≥ 2): every height h < h0 (i.e. d·u < h0) fails. -/
theorem split_row_sound {k a h0 h : ℕ} (hm : (k,a,h0) ∈ splitRows) (hk : 0 < k) (hh : h < h0) :
    1/(2:ℚ)^128 < PorsOrder.expectation 20 h k a :=
  covered_height (H := h0 - 1) hk (by omega) (List.all_eq_true.mp splitCovered_true (k,a,h0) hm)

end FloorStudy.RiskLower20
