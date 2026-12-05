import FloorStudy.PorsBounds.Main
import FloorStudy.RiskLower20.Main

/-!
Generic rejection rules for the q = 2^20 PORS+FP gas certificate.
The finite certificate supplies only natural-number side conditions to these rules.
The bounds and gas calculation come from the unchanged study model.
-/

namespace FloorStudy.PorsExclusion20

open PorsBounds
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd

/-- Cheapest signer consistent with full-word capacity and a nonempty WOTS layer. -/
def minSigning (d u k a : ℕ) : ℕ :=
  d * (2^u * 245 - 1 + 2) + (3 * (k * 2^a) - 1) + 2

theorem minSigning_le_cap {d u k a w l s m : ℕ}
    (ha : PorsAdmissible 20 d u k a w l s m) :
    minSigning d u k a ≤ 10000000 := by
  have hs := signer_lower ha
  have hp := length_radix_ge_243 ha
  have hw : 2 ≤ w := ha.2.2.2.2.1
  have hr := radix_le_attempts (by omega : 0 < w)
    ha.2.2.2.2.2.1 ha.2.2.2.2.2.2.2.1
  have ht : 2^u * 245 ≤ 2^u * (l*w + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hinner : 2^u * 245 - 1 + 2 ≤
      2^u * (l*w + 2) - 1 + PorsRadix.attempts w l s := by omega
  have hm := Nat.mul_le_mul_left d hinner
  unfold minSigning
  omega

/-- A certificate signer row excludes every radix, length, digit sum and chooser output. -/
theorem sign_reject {d u k a w l s m : ℕ}
    (hf : 10000000 < minSigning d u k a) :
    ¬ PorsAdmissible 20 d u k a w l s m := by
  intro ha
  exact (not_lt_of_ge (minSigning_le_cap ha)) hf

/-- A signer failure at one hypertree layer and height one closes the entire pair. -/
theorem sign_corner_reject {d u k a w l s m : ℕ}
    (hf : 10000000 < minSigning 1 1 k a) :
    ¬ PorsAdmissible 20 d u k a w l s m := by
  intro ha
  have hd : 0 < d := ha.1
  have hu : 0 < u := ha.2.1
  have hp : 2^1 ≤ 2^u := Nat.pow_le_pow_right (by decide) (by omega)
  have hi : 2^1 * 245 - 1 + 2 ≤ 2^u * 245 - 1 + 2 := by
    have := Nat.mul_le_mul_right 245 hp
    omega
  have hm := Nat.le_mul_of_pos_left (2^u * 245 - 1 + 2) hd
  have hc : minSigning 1 1 k a ≤ minSigning d u k a := by
    unfold minSigning
    omega
  exact (not_lt_of_ge ((hc).trans (minSigning_le_cap ha))) hf

/-- Gas at the smallest admissible chooser output, deficit and length. -/
def gasBase (d u k a l : ℕ) : ℕ :=
  trackGas (porsBytes d u k (start k a) l)
    (1 + k + start k a + 2*d + d*u)

/-- A failed lower corner excludes every larger layer, height, geometry and length. -/
theorem gas_reject {d u k a w l s m d₀ u₀ k₀ a₀ l₀ : ℕ}
    (ha : PorsAdmissible 20 d u k a w l s m)
    (hd : d₀ ≤ d) (hu : u₀ ≤ u) (hk : k₀ ≤ k)
    (hA : a₀ ≤ a) (hl : l₀ ≤ l)
    (hf : 147693 ≤ gasBase d₀ u₀ k₀ a₀ l₀) :
    ¬ StrictGas 20 (porsBytes d u k m l) (porsVerifier d u k m w l s) := by
  exact gas_reject_lower ha hd hu hk hA hl hf

/-- A length tail is closed by one failed lower-corner gas calculation. -/
theorem length_reject {d u k a w l s m L : ℕ}
    (ha : PorsAdmissible 20 d u k a w l s m)
    (hL : L ≤ l) (hf : 147693 ≤ gasBase d u k a L) :
    ¬ StrictGas 20 (porsBytes d u k m l) (porsVerifier d u k m w l s) :=
  gas_reject ha le_rfl le_rfl le_rfl le_rfl hL hf

/-- Exact signer work can be used after evaluating one WOTS layer. -/
theorem exact_sign_reject {d u k a w l s m : ℕ}
    (hf : 10000000 <
      d * (2^u * (l*w + 2) - 1 + PorsRadix.attempts w l s) +
      (3 * (k * 2^a) - 1) + 2) :
    ¬ PorsAdmissible 20 d u k a w l s m := by
  intro ha
  exact (not_lt_of_ge (signer_lower ha)) hf

/-- The composition bound rejects an entire initial interval of deficits. -/
theorem composition_reject {d u k a w l s m Dx : ℕ}
    (hD : deficit w l s ≤ Dx)
    (hf : 10000000 < slb d u k a l ((Dx + (l - 1)).choose (l - 1)) w) :
    ¬ PorsAdmissible 20 d u k a w l s m :=
  radix_tail le_rfl hD hf

/-- A checked signer lower bound closes the infinite radix tail. -/
theorem radix_reject {d u k a w l s m Dx W : ℕ}
    (hW : W ≤ w) (hD : deficit w l s ≤ Dx)
    (hf : 10000000 < slb d u k a l ((Dx + (l - 1)).choose (l - 1)) W) :
    ¬ PorsAdmissible 20 d u k a w l s m :=
  radix_tail hW hD hf

/-- A risk certificate at a taller tree rejects every shorter tree at the same geometry. -/
theorem risk_reject {d u k a w l s m H : ℕ}
    (hh : d*u ≤ H) (hc : RiskLower20.covered H k a = true) :
    ¬ PorsAdmissible 20 d u k a w l s m := by
  intro ha
  exact risk_tail hh (RiskLower20.covered_sound ha.2.2.1 hc) ha

/-- A cutoff in the certificate's risk list excludes all lower heights. -/
theorem risk_row_reject {d u k a w l s m H : ℕ}
    (hr : (k,a,H) ∈ RiskLower20.riskRows) (hh : d*u ≤ H) :
    ¬ PorsAdmissible 20 d u k a w l s m := by
  exact risk_reject hh (List.all_eq_true.mp RiskLower20.riskCovered_true (k,a,H) hr)

/-- A split row's strict risk boundary excludes the prefix of heights. -/
theorem split_risk_reject {d u k a w l s m h₀ : ℕ}
    (hr : (k,a,h₀) ∈ RiskLower20.splitRows) (hh : d*u < h₀) :
    ¬ PorsAdmissible 20 d u k a w l s m := by
  have hs : d*u ≤ h₀ - 1 := by omega
  exact risk_reject hs
    (List.all_eq_true.mp RiskLower20.splitCovered_true (k,a,h₀) hr)

end FloorStudy.PorsExclusion20
