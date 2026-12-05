import FloorStudy.RiskLower16.Chunk00
import FloorStudy.RiskLower16.Chunk01
import FloorStudy.RiskLower16.Chunk02
import FloorStudy.RiskLower16.Chunk03
import FloorStudy.RiskLower16.Chunk04
import FloorStudy.RiskLower16.Chunk05
import FloorStudy.RiskLower16.Chunk06
import FloorStudy.RiskLower16.Chunk07
import FloorStudy.RiskLower16.Chunk08
import FloorStudy.RiskLower16.Chunk09
import FloorStudy.RiskLower16.Chunk10
import FloorStudy.RiskLower16.Chunk11
import FloorStudy.RiskLower16.Chunk12
import FloorStudy.RiskLower16.Chunk13
import FloorStudy.RiskLower16.Chunk14
import FloorStudy.RiskLower16.Chunk15
import FloorStudy.RiskLower16.Chunk16
import FloorStudy.RiskLower16.Chunk17
import FloorStudy.RiskLower16.Chunk18
import FloorStudy.RiskLower16.Chunk19
import FloorStudy.RiskLower16.Chunk20
import FloorStudy.RiskLower16.Chunk21
import FloorStudy.RiskLower16.Chunk22
import FloorStudy.RiskLower16.Chunk23

namespace FloorStudy.RiskLower16
open _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa

def groups : List Group := chunk00 ++ chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++ chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20 ++ chunk21 ++ chunk22 ++ chunk23
theorem groups_valid : groups.all groupValid = true := by
  simp only [groups, List.all_append, chunk00_valid, chunk01_valid, chunk02_valid, chunk03_valid, chunk04_valid, chunk05_valid, chunk06_valid, chunk07_valid, chunk08_valid, chunk09_valid, chunk10_valid, chunk11_valid, chunk12_valid, chunk13_valid, chunk14_valid, chunk15_valid, chunk16_valid, chunk17_valid, chunk18_valid, chunk19_valid, chunk20_valid, chunk21_valid, chunk22_valid, chunk23_valid, Bool.true_and]

def covered (h k a : ℕ) : Bool := groups.any (fun g => dominates g.top (h,k,a,0))
theorem covered_sound {h k a : ℕ} (hk : 0 < k) (hv : covered h k a = true) :
    1/(2:ℚ)^128 < PorsOrder.expectation 16 h k a := by
  obtain ⟨g, hg, hd⟩ := List.any_eq_true.mp hv
  have hvalid := Bool.and_eq_true_iff.mp (List.all_eq_true.mp groups_valid g hg)
  exact dominated_rejection g.top (h,k,a,0) hk hvalid.1 hd

def endpoints : List Row := groups.flatMap Group.members
theorem endpoint_sound (row : Row) (hm : row ∈ endpoints) (hk : 0 < row.2.1) :
    1/(2:ℚ)^128 < PorsOrder.expectation 16 row.1 row.2.1 row.2.2.1 := by
  obtain ⟨g,hg,hr⟩ := List.mem_flatMap.mp hm
  exact group_sound g (List.all_eq_true.mp groups_valid g hg) row hr hk

end FloorStudy.RiskLower16
