import FloorStudy.RiskLower20.Bounds

/-! Reusable grouping lemmas: one kernel-checked replacement row rejects every
certificate endpoint it dominates componentwise in (h, k, a), by
`PorsOrder.risk_antitone`. -/

namespace FloorStudy.RiskLower20
open _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa

/-- A replacement row (height, leaf count, log population, retained terms R). -/
abbrev Row := ℕ × ℕ × ℕ × ℕ
/-- A certificate rejection endpoint (height, leaf count, log population). -/
abbrev Endpoint := ℕ × ℕ × ℕ

def rowValid : Row → Bool
  | (h,k,a,R) => valid h k a R

def dominates (top : Row) (e : Endpoint) : Bool :=
  decide (e.1 ≤ top.1 ∧ e.2.1 ≤ top.2.1 ∧ e.2.2 ≤ top.2.2.1)

theorem dominated_rejection (top : Row) (e : Endpoint) (hk : 0 < e.2.1)
    (hv : rowValid top = true) (hd : dominates top e = true) :
    1/(2:ℚ)^128 < PorsOrder.expectation 20 e.1 e.2.1 e.2.2 := by
  rcases top with ⟨H,K,A,R⟩
  rcases e with ⟨h,k,a⟩
  simp only [dominates, decide_eq_true_iff] at hd
  exact (rejection hv).trans_le (PorsOrder.risk_antitone 20 h H k K a A hk hd.1 hd.2.1 hd.2.2)

structure Group where
  top : Row
  members : List Endpoint

def groupValid (g : Group) : Bool :=
  rowValid g.top && g.members.all (dominates g.top)

theorem group_sound (g : Group) (hv : groupValid g = true)
    (e : Endpoint) (hm : e ∈ g.members) (hk : 0 < e.2.1) :
    1/(2:ℚ)^128 < PorsOrder.expectation 20 e.1 e.2.1 e.2.2 := by
  have hh := Bool.and_eq_true_iff.mp hv
  exact dominated_rejection g.top e hk hh.1 (List.all_eq_true.mp hh.2 e hm)

end FloorStudy.RiskLower20
