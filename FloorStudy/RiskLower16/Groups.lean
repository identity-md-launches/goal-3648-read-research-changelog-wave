import FloorStudy.RiskLower16.Bounds

namespace FloorStudy.RiskLower16
open _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa

/-- A certificate endpoint, in the order (height, leaf count, log population, terms). -/
abbrev Row := ℕ × ℕ × ℕ × ℕ

def rowValid : Row → Bool
  | (h,k,a,R) => valid h k a R

/-- Only the first three coordinates matter for antitonicity. -/
def dominates (top row : Row) : Bool :=
  decide (row.1 ≤ top.1 ∧ row.2.1 ≤ top.2.1 ∧ row.2.2.1 ≤ top.2.2.1)

theorem dominated_rejection (top row : Row) (hk : 0 < row.2.1)
    (hv : rowValid top = true) (hd : dominates top row = true) :
    1/(2:ℚ)^128 < PorsOrder.expectation 16 row.1 row.2.1 row.2.2.1 := by
  rcases top with ⟨H,K,A,R⟩
  rcases row with ⟨h,k,a,r⟩
  simp only [dominates, decide_eq_true_iff] at hd
  exact (rejection hv).trans_le (PorsOrder.risk_antitone 16 h H k K a A hk hd.1 hd.2.1 hd.2.2)

structure Group where
  top : Row
  members : List Row

def groupValid (g : Group) : Bool :=
  rowValid g.top && g.members.all (dominates g.top)

theorem group_sound (g : Group) (hv : groupValid g = true)
    (row : Row) (hm : row ∈ g.members) (hk : 0 < row.2.1) :
    1/(2:ℚ)^128 < PorsOrder.expectation 16 row.1 row.2.1 row.2.2.1 := by
  have hh := Bool.and_eq_true_iff.mp hv
  exact dominated_rejection g.top row hk hh.1 (List.all_eq_true.mp hh.2 row hm)

end FloorStudy.RiskLower16
