import FloorStudy.RiskLower20.Main

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

/-! Typed probe: each statement is restated independently and elaborated
against the exported declarations; axioms are printed. -/

namespace FloorStudy.RiskLower20.Probe
open Finset
open _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa
open FloorStudy.RiskLower20 (qlow squares numerator valid groups groupValid endpoints
  covered riskRows splitRows)

/-- The initial value and directed squarings of the mantissa lower bound. -/
theorem probe_squaring (h : ℕ) (hh : h ≤ 1024) :
    qlow h = squares (2^1024) (2^1024 - 2^(1024-h)) 20 :=
  FloorStudy.RiskLower20.qlow_eq h hh

/-- Rounding direction: the scaled floor value is a lower bound on (1-2^-h)^(2^20). -/
theorem probe_power (h : ℕ) :
    (qlow h : ℚ) / (2:ℚ)^1024 ≤ (1-1/(2:ℚ)^h)^(2^20 : ℕ) :=
  FloorStudy.RiskLower20.power_bound h

/-- The retained binomial window r = 1..R of the clipped mass, as an exact integer. -/
theorem probe_numerator (h k a R : ℕ) :
    (numerator h k a R : ℚ) / (2:ℚ)^(h*R) =
    ∑ r ∈ range R, ((1048576 : ℕ).choose (r+1) : ℚ) *
      (1/(2:ℚ)^h)^(r+1) * ((min (r+1) (2^a)*k).choose k : ℚ) :=
  FloorStudy.RiskLower20.numerator_eq h k a R

/-- A successful integer comparison gives strict risk above 2^-128. -/
theorem probe_rule (h k a R : ℕ)
    (hr : R ≤ 1048576)
    (hc : (2^a*k).choose k * 2^(1024+h*R) < qlow h * numerator h k a R * 2^128) :
    1/(2:ℚ)^128 < PorsOrder.expectation 20 h k a := by
  apply FloorStudy.RiskLower20.rejection (R:=R)
  have hq : FloorStudy.RiskLower20.q = 1048576 := by decide
  exact decide_eq_true (by simpa only [FloorStudy.RiskLower20.fast_eq, hq] using And.intro hr hc)

/-- Transfer to all lower heights with `risk_antitone`. -/
theorem probe_height (h H k a R : ℕ) (hk : 0 < k) (hh : h ≤ H)
    (hv : valid H k a R = true) :
    1/(2:ℚ)^128 < PorsOrder.expectation 20 h k a :=
  FloorStudy.RiskLower20.reject_height hk hh hv

/-- Kernel-checked comparisons for every group root and dominance relation. -/
theorem probe_cert_comparisons : groups.all groupValid = true :=
  FloorStudy.RiskLower20.groups_valid

/-- Every certificate rejection row is covered at its greatest rejected height. -/
theorem probe_certificate_coverage :
    riskRows.all (fun row => covered row.2.2 row.1 row.2.1) = true ∧
    splitRows.all (fun row => covered (row.2.2 - 1) row.1 row.2.1) = true :=
  ⟨FloorStudy.RiskLower20.riskCovered_true, FloorStudy.RiskLower20.splitCovered_true⟩

theorem probe_endpoint (h k a : ℕ) (hk : 0 < k) (hm : (h,k,a) ∈ endpoints) :
    1/(2:ℚ)^128 < PorsOrder.expectation 20 h k a :=
  FloorStudy.RiskLower20.endpoint_sound (h,k,a) hm hk

theorem probe_covered (h k a : ℕ) (hk : 0 < k) (hv : covered h k a = true) :
    1/(2:ℚ)^128 < PorsOrder.expectation 20 h k a :=
  FloorStudy.RiskLower20.covered_sound hk hv

/-- q20 certificate `risk` rows: all h ≤ h_reach rejected. -/
theorem probe_risk_rows (k a H h : ℕ) (hm : (k,a,H) ∈ riskRows) (hk : 0 < k) (hh : h ≤ H) :
    1/(2:ℚ)^128 < PorsOrder.expectation 20 h k a :=
  FloorStudy.RiskLower20.risk_row_sound hm hk hh

/-- q20 certificate `split` rows: all h < h0 rejected. -/
theorem probe_split_rows (k a h0 h : ℕ) (hm : (k,a,h0) ∈ splitRows) (hk : 0 < k) (hh : h < h0) :
    1/(2:ℚ)^128 < PorsOrder.expectation 20 h k a :=
  FloorStudy.RiskLower20.split_row_sound hm hk hh

#print axioms probe_squaring
#print axioms probe_power
#print axioms probe_numerator
#print axioms probe_rule
#print axioms probe_height
#print axioms probe_cert_comparisons
#print axioms probe_certificate_coverage
#print axioms probe_endpoint
#print axioms probe_covered
#print axioms probe_risk_rows
#print axioms probe_split_rows

end FloorStudy.RiskLower20.Probe
