import FloorStudy.PorsBounds.Main

/-!
# Typed probe for `FloorStudy.PorsBounds`

Each probe restates its proposition against the unchanged `FloorStudy.PorsAdmissible`,
`FloorStudy.trackGas` (exact nearest-even rounding, raw H) and the prior definitions, proves
it with the exported declaration, and prints its axioms.
-/

namespace FloorStudy.PorsBounds.Probe

open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd
open _root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85

/-- Chooser window, supported start, first acceptance, 20th-cutoff fallback, positive work. -/
theorem probe_chooser {p d u k a w l s m : ℕ}
    (h : FloorStudy.PorsAdmissible p d u k a w l s m) :
    (k - 1) * a - 22 ≤ m ∧ m ≤ (k - 1) * a - 22 + 19 ∧
      0 < PorsCdf.count (FloorStudy.porsTree k a) k ((k - 1) * a - 22) ∧
      (PorsModel.accepts (FloorStudy.porsTree k a) d u k a w l s m ∨ m = (k - 1) * a - 22 + 19) ∧
      (∀ j, (k - 1) * a - 22 ≤ j → j < m →
        ¬ PorsModel.accepts (FloorStudy.porsTree k a) d u k a w l s j) ∧
      ((∀ j, (k - 1) * a - 22 ≤ j → j ≤ (k - 1) * a - 22 + 18 →
        ¬ PorsModel.accepts (FloorStudy.porsTree k a) d u k a w l s j) →
          m = (k - 1) * a - 22 + 19) ∧
      1 ≤ PorsModel.cost (FloorStudy.porsTree k a) k a m :=
  ⟨(choice_window h).1, (choice_window h).2.1, (choice_window h).2.2.1,
    accepts_or_fallback h, fun _ hj hjm ↦ first_accept h hj hjm, fallback h, work_pos h⟩

/-- An empty count at the supported start rejects the pair `(k,a)`. -/
theorem probe_start_empty {p d u k a w l s m : ℕ}
    (h0 : PorsCdf.count (FloorStudy.porsTree k a) k ((k - 1) * a - 22) = 0) :
    ¬ FloorStudy.PorsAdmissible p d u k a w l s m := start_empty h0

/-- Byte, raw-H and signer bounds valid at every admissible tuple (no gas cut). -/
theorem probe_envelope {p d u k a w l s m : ℕ}
    (h : FloorStudy.PorsAdmissible p d u k a w l s m) :
    a ≤ 21 ∧ u ≤ 15 ∧ 19 ≤ l ∧ 243 ≤ l * w ∧ (w - 1) * l - s ≤ 445 ∧ s ≤ (w - 1) * l ∧
      w ≤ PorsRadix.attempts w l s ∧
      1 + k + ((k - 1) * a - 22) + 2 * d + d * u ≤ FloorStudy.porsVerifier d u k m w l s ∧
      d * (2^u * (l*w + 2) - 1 + PorsRadix.attempts w l s) + (3 * (k * 2^a) - 1) + 2 ≤
        10000000 ∧
      w^l ≤ 10000000 * ((w - 1) * l - s + (l - 1)).choose (l - 1) :=
  ⟨a_le_21 h, u_le_15 h, length_ge_19 h, length_radix_ge_243 h, deficit_le_445 h,
    sum_le_of_live h.2.2.2.2.2.2.2.1,
    radix_le_attempts (by have := h.2.2.2.2.1; omega) h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1,
    verifier_ge_min h, signer_lower h, capacity_le_cap_compositions h⟩

/-- Strict cut at q = 2^16 (G < 127520). -/
theorem probe_strict16 {d u k a w l s m : ℕ}
    (h : FloorStudy.PorsAdmissible 16 d u k a w l s m)
    (hg : FloorStudy.trackGas (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s) < 127520) :
    FloorStudy.porsBytes d u k m l ≤ 3187 ∧ k + m ≤ 176 ∧ d ≤ 9 ∧ l ≤ 194 ∧ d * u ≤ 176 ∧
      a ≤ 21 ∧ u ≤ 15 ∧ 19 ≤ l ∧ 243 ≤ l * w ∧ (w - 1) * l - s ≤ 445 ∧
      (k - 1) * a - 22 ≤ m ∧ m ≤ (k - 1) * a - 22 + 19 :=
  strict16_envelope h hg

/-- Strict cut at q = 2^20 (G < 147693). -/
theorem probe_strict20 {d u k a w l s m : ℕ}
    (h : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hg : FloorStudy.trackGas (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s) < 147693) :
    FloorStudy.porsBytes d u k m l ≤ 3692 ∧ k + m ≤ 208 ∧ d ≤ 11 ∧ l ≤ 226 ∧ d * u ≤ 208 ∧
      a ≤ 21 ∧ u ≤ 15 ∧ 19 ≤ l ∧ 243 ≤ l * w ∧ (w - 1) * l - s ≤ 445 ∧
      (k - 1) * a - 22 ≤ m ∧ m ≤ (k - 1) * a - 22 + 19 :=
  strict20_envelope h hg

/-- Gas test at a lower corner, monotone in d,u,k,a,l (endpoint check closes the tail). -/
theorem probe_gas_reject {p d u k a w l s m d0 u0 k0 a0 l0 : ℕ}
    (h : FloorStudy.PorsAdmissible p d u k a w l s m)
    (hd : d0 ≤ d) (hu : u0 ≤ u) (hk : k0 ≤ k) (ha : a0 ≤ a) (hl : l0 ≤ l)
    (fail : FloorStudy.ForsBounds.cutoff p ≤
      FloorStudy.trackGas (FloorStudy.porsBytes d0 u0 k0 ((k0 - 1) * a0 - 22) l0)
        (1 + k0 + ((k0 - 1) * a0 - 22) + 2 * d0 + d0 * u0)) :
    ¬ FloorStudy.trackGas (FloorStudy.porsBytes d u k m l)
        (FloorStudy.porsVerifier d u k m w l s) < FloorStudy.ForsBounds.cutoff p :=
  gas_reject_lower h hd hu hk ha hl fail

/-- Deficit gas tail: a failure at D0 closes every D ≥ D0. -/
theorem probe_deficit_gas_tail {p B d u k m w l s D0 : ℕ} (hD : D0 ≤ (w - 1) * l - s)
    (fail : FloorStudy.ForsBounds.cutoff p ≤
      FloorStudy.trackGas B (1 + k + m + d * (D0 + 2) + d * u)) :
    ¬ FloorStudy.trackGas B (FloorStudy.porsVerifier d u k m w l s) <
        FloorStudy.ForsBounds.cutoff p :=
  deficit_gas_tail hD fail

/-- The radix signing lower bound is monotone in w. -/
theorem probe_slb_mono {d u k a l C w w' : ℕ} (hw : w ≤ w') :
    d * (2^u * (l*w + 2) - 1 + max w ((w^l + C - 1) / C)) + (3 * (k * 2^a) - 1) + 2 ≤
      d * (2^u * (l*w' + 2) - 1 + max w' ((w'^l + C - 1) / C)) + (3 * (k * 2^a) - 1) + 2 :=
  slb_mono hw

/-- Radix/deficit tail: one failing endpoint w0 with composition bound at Dx closes all
w ≥ w0 and all D ≤ Dx. -/
theorem probe_radix_tail {p d u k a w l s m Dx w0 : ℕ} (hw : w0 ≤ w)
    (hD : (w - 1) * l - s ≤ Dx)
    (fail : 10000000 < d * (2^u * (l*w0 + 2) - 1 +
        max w0 ((w0^l + (Dx + (l - 1)).choose (l - 1) - 1) / (Dx + (l - 1)).choose (l - 1))) +
        (3 * (k * 2^a) - 1) + 2) :
    ¬ FloorStudy.PorsAdmissible p d u k a w l s m :=
  radix_tail hw hD fail

/-- Capacity and empty-layer rejections. -/
theorem probe_capacity_layer {p d u k a w l s m w1 : ℕ} :
    (w ≤ w1 → w1^l < 2^128 → ¬ FloorStudy.PorsAdmissible p d u k a w l s m) ∧
      ((w - 1) * l < s → ¬ FloorStudy.PorsAdmissible p d u k a w l s m) :=
  ⟨capacity_tail, empty_layer⟩

/-- Risk tail via the prior's antitone expectation. -/
theorem probe_risk_tail {p d u k a w l s m H0 : ℕ} (hh : d * u ≤ H0)
    (bad : 1 / (2:ℚ)^128 <
      _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsOrder.expectation
        p H0 k a) :
    ¬ FloorStudy.PorsAdmissible p d u k a w l s m := risk_tail hh bad

#print axioms probe_chooser
#print axioms probe_start_empty
#print axioms probe_envelope
#print axioms probe_strict16
#print axioms probe_strict20
#print axioms probe_gas_reject
#print axioms probe_deficit_gas_tail
#print axioms probe_slb_mono
#print axioms probe_radix_tail
#print axioms probe_capacity_layer
#print axioms probe_risk_tail

end FloorStudy.PorsBounds.Probe
