import FloorStudy.ForsRows16.Data

namespace FloorStudy.ForsRows16
open FloorStudy.ForsRiskBounds

/-- Read a certificate row by its original zero-based JSON index. -/
def cornerAt (i : Fin 220) : Corner :=
  corners.get ⟨i.val, corners_length.symm ▸ i.isLt⟩

theorem corner_valid (i : Fin 220) :
    CornerCertificate (2^512) 16
      (cornerAt i).h (cornerAt i).m (cornerAt i).a (cornerAt i).z (cornerAt i).low :=
  corner_valid_of_mem (List.get_mem corners _)

/-- Reject any positive-k query dominated by the indexed corner. -/
theorem corner_reject (i : Fin 220) {h k a z : ℕ}
    (hk : 0 < k) (hh : h ≤ (cornerAt i).h) (hm : k-1 ≤ (cornerAt i).m)
    (ha : a ≤ (cornerAt i).a) (hz : z ≤ (cornerAt i).z) :
    ¬ Secure 16 h k a z :=
  corner_certificate (corner_valid i) hk hh hm ha hz

/-- The terminal boundary holds over every permitted exponent. -/
theorem terminal_least_z (z : ℕ) (hz : 16 ≤ z) :
    Secure 16 15 9 16 z ↔ 17 ≤ z :=
  terminal_certificate terminal_valid z hz

/-- At k=1 the prior's exact binomial average counts every outcome. -/
theorem k1_exact_risk (h a : ℕ) : exactRisk (2^16) h 1 a = 1 := by
  rw [risk_expansion]
  simp [coefficient]

/-- Separate rejection for k=1, using the exact model risk. -/
theorem k1_reject {h a z : ℕ} (hz : z < 128) : ¬ Secure 16 h 1 a z := by
  unfold Secure
  rw [k1_exact_risk, one_mul]
  exact not_le_of_gt (pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) hz)

end FloorStudy.ForsRows16
