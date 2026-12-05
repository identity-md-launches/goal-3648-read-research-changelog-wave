import FloorStudy.PorsExclusion16.Radices

namespace FloorStudy.PorsExclusion16

open PorsBounds

/-- Gas at a chosen deficit, using the least chooser output `start k a`. -/
def gasAt (d u k a l D : ℕ) : ℕ :=
  trackGas (porsBytes d u k (start k a) l)
    (1 + k + start k a + d*(D+2) + d*u)

/-- A failing gas value at deficit `D₀` closes every larger deficit. -/
theorem gas_deficit_reject {d u k a w l s m D₀ : ℕ}
    (ha : PorsAdmissible 16 d u k a w l s m)
    (hD : D₀ ≤ deficit w l s)
    (hf : 127520 ≤ gasAt d u k a l D₀) :
    ¬ StrictGas 16 (porsBytes d u k m l) (porsVerifier d u k m w l s) := by
  have hB : porsBytes d u k (start k a) l ≤ porsBytes d u k m l :=
    bytes_mono le_rfl le_rfl le_rfl (choice_window ha).1 le_rfl
  have hH : 1 + k + start k a + d*(D₀+2) + d*u ≤
      porsVerifier d u k m w l s := by
    rw [verifier_eq]
    have hd := Nat.mul_le_mul_left d (show D₀ + 2 ≤ deficit w l s + 2 by omega)
    have hm := (choice_window ha).1
    omega
  exact not_strict_of_le hB hH (by
    simpa [PorsBounds.cutoff, FloorStudy.ForsBounds.cutoff, gasAt] using hf)

/-- Thus a strict-gas point has deficit below any failed `D₀`. -/
theorem deficit_lt_of_gas_fail {d u k a w l s m D₀ : ℕ}
    (ha : PorsAdmissible 16 d u k a w l s m)
    (hg : StrictGas 16 (porsBytes d u k m l) (porsVerifier d u k m w l s))
    (hf : 127520 ≤ gasAt d u k a l D₀) :
    deficit w l s < D₀ := by
  by_contra hn
  exact (gas_deficit_reject ha (by omega) hf) hg

/-- A valid full-word radix is at least the checked table entry. -/
theorem admissible_min_radix {d u k a w l s m : ℕ}
    (ha : PorsAdmissible 16 d u k a w l s m)
    (hg : StrictGas 16 (porsBytes d u k m l) (porsVerifier d u k m w l s)) :
    minRadix l ≤ w := by
  have hl := length_ge_19 ha
  have hL := (strict16_envelope ha hg).2.2.2.1
  exact minRadix_le hl hL ha.2.2.2.2.2.2.1

end FloorStudy.PorsExclusion16
