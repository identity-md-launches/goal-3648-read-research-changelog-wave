import FloorStudy.RiskLower16.Endpoints

set_option maxRecDepth 4096
set_option exponentiation.threshold 1024

namespace FloorStudy.RiskLower16
open Finset
open _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa

theorem probe_squaring (h : ℕ) (hh : h ≤ 512) :
    qlow h = squares (2^512) (2^512 - 2^(512-h)) 16 :=
  qlow_eq h hh

theorem probe_power (h : ℕ) :
    (qlow h : ℚ) / (2:ℚ)^512 ≤ (1-1/(2:ℚ)^h)^(2^16 : ℕ) :=
  power_bound h

theorem probe_numerator (h k a R : ℕ) :
    (numerator h k a R : ℚ) / (2:ℚ)^(h*R) =
    ∑ r ∈ range R, ((65536 : ℕ).choose (r+1) : ℚ) *
      (1/(2:ℚ)^h)^(r+1) * ((min (r+1) (2^a)*k).choose k : ℚ) :=
  numerator_eq h k a R

theorem probe_rule (h k a R : ℕ)
    (hr : R ≤ 65536)
    (hc : (2^a*k).choose k * 2^(512+h*R) < qlow h * numerator h k a R * 2^128) :
    1/(2:ℚ)^128 < PorsOrder.expectation 16 h k a := by
  apply rejection (R:=R)
  have hq : q = 65536 := by decide
  exact decide_eq_true (by simpa only [fast_eq, hq] using And.intro hr hc)

theorem probe_height (h H k a R : ℕ) (hk : 0 < k) (hh : h ≤ H)
    (hv : valid H k a R = true) :
    1/(2:ℚ)^128 < PorsOrder.expectation 16 h k a :=
  reject_height hk hh hv

theorem probe_cert_comparisons :
    groups.all groupValid = true :=
  groups_valid

theorem probe_endpoint (h k a R : ℕ) (hk : 0 < k)
    (hm : (h,k,a,R) ∈ endpoints) :
    1/(2:ℚ)^128 < PorsOrder.expectation 16 h k a :=
  endpoint_sound (h,k,a,R) hm hk

theorem probe_covered (h k a : ℕ) (hk : 0 < k) (hv : covered h k a = true) :
    1/(2:ℚ)^128 < PorsOrder.expectation 16 h k a :=
  covered_sound hk hv

#print axioms probe_squaring
#print axioms probe_power
#print axioms probe_numerator
#print axioms probe_rule
#print axioms probe_height
#print axioms probe_cert_comparisons
#print axioms probe_endpoint
#print axioms probe_covered
end FloorStudy.RiskLower16
