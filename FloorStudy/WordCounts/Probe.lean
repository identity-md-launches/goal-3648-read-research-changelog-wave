import FloorStudy.WordCounts.Main

/-! Typed probe for the WOTS+C layer-count interface `FloorStudy.WordCounts`.
Each proposition is restated independently of the exported names' statements. -/

namespace FloorStudy.WordCounts.Probe

open Finset

/-- Packed coefficient formula for every `w l s` and every base `B > w^l + 1`. -/
theorem probe_card_packed (B w l s : ℕ) (hB : w^l + 1 < B) :
    Fintype.card {x : Fin l → Fin w // ∑ i, (x i).val = s} =
      ((∑ d ∈ range w, B^d)^l / B^s % B) % (B-1) :=
  FloorStudy.WordCounts.card_eq_packedAt B w l s hB

/-- The canonical computable count (base `w^l + 2`). -/
theorem probe_card_count (w l s : ℕ) :
    Fintype.card {x : Fin l → Fin w // ∑ i, (x i).val = s} = FloorStudy.WordCounts.count w l s :=
  FloorStudy.WordCounts.card_eq_count w l s

/-- Complement `D = l*(w-1) - s` on its domain. -/
theorem probe_complement (w l s : ℕ) (hs : s ≤ l*(w-1)) :
    Fintype.card {x : Fin l → Fin w // ∑ i, (x i).val = s} =
      Fintype.card {x : Fin l → Fin w // ∑ i, (x i).val = l*(w-1) - s} :=
  FloorStudy.WordCounts.card_complement w l s hs

/-- Empty above the maximal sum; a positive count implies an attainable sum. -/
theorem probe_zero_above (w l s : ℕ) (hs : l*(w-1) < s) :
    Fintype.card {x : Fin l → Fin w // ∑ i, (x i).val = s} = 0 :=
  FloorStudy.WordCounts.card_eq_zero_of_lt w l s hs

/-- `layer_bound` tail in complement form, monotone in the bound on `D`. -/
theorem probe_tail (w l s V : ℕ) (hl : 0 < l) (hD : l*(w-1) - s ≤ V) :
    Fintype.card {x : Fin l → Fin w // ∑ i, (x i).val = s} ≤ (l + V - 1).choose (l-1) :=
  FloorStudy.WordCounts.card_le_tail w l s V hl hD

/-- Exact ceiling from a positive count: least `t` with `w^l ≤ t * count`. -/
theorem probe_ceiling {w l s : ℕ} (live : 0 < FloorStudy.WordCounts.count w l s) (t : ℕ) :
    FloorStudy.WordCounts.ceilAttempts w l s ≤ t ↔ w^l ≤ t * FloorStudy.WordCounts.count w l s :=
  FloorStudy.WordCounts.ceilAttempts_spec live t

/-- Exclusion from a tail bound and a trial attempts budget. -/
theorem probe_tail_exclusion {w l s V t : ℕ} (hl : 0 < l) (hD : l*(w-1) - s ≤ V)
    (live : 0 < Fintype.card {x : Fin l → Fin w // ∑ i, (x i).val = s})
    (shortfall : t * (l + V - 1).choose (l-1) < w^l) :
    t < (w^l + FloorStudy.WordCounts.count w l s - 1) / FloorStudy.WordCounts.count w l s :=
  FloorStudy.WordCounts.attempts_gt_of_tail hl hD live shortfall

/-- Both families' prior `attempts` are this ceiling. -/
theorem probe_attempts (w l s : ℕ) :
    _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix.attempts w l s =
      (w^l + FloorStudy.WordCounts.count w l s - 1) / FloorStudy.WordCounts.count w l s ∧
    _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.PorsRadix.attempts w l s =
      (w^l + FloorStudy.WordCounts.count w l s - 1) / FloorStudy.WordCounts.count w l s :=
  ⟨FloorStudy.WordCounts.pors_attempts_eq w l s, FloorStudy.WordCounts.fors_attempts_eq w l s⟩

/-- Kernel evaluations at the attainment witnesses (5,56,160) and (6,50,180). -/
theorem probe_witnesses :
    Fintype.card {x : Fin 56 → Fin 5 // ∑ i, (x i).val = 160} = 1295964608183054071268961816955863 ∧
    Fintype.card {x : Fin 56 → Fin 5 // ∑ i, (x i).val = 64} = 1295964608183054071268961816955863 ∧
    _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix.attempts 5 56 160 = 1070847 ∧
    _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.PorsRadix.attempts 5 56 160 = 1070847 ∧
    Fintype.card {x : Fin 50 → Fin 6 // ∑ i, (x i).val = 180} = 583311340952280327232898573684065 ∧
    Fintype.card {x : Fin 50 → Fin 6 // ∑ i, (x i).val = 70} = 583311340952280327232898573684065 ∧
    _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix.attempts 6 50 180 = 1385678 ∧
    _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.PorsRadix.attempts 6 50 180 = 1385678 := by
  obtain ⟨a1, a2, a3⟩ := FloorStudy.WordCounts.eval_5_56_160
  obtain ⟨b1, b2, b3⟩ := FloorStudy.WordCounts.eval_6_50_180
  refine ⟨(probe_card_count ..).trans a1, (probe_card_count ..).trans a2,
    (FloorStudy.WordCounts.pors_attempts_eq ..).trans a3,
    (FloorStudy.WordCounts.fors_attempts_eq ..).trans a3,
    (probe_card_count ..).trans b1, (probe_card_count ..).trans b2,
    (FloorStudy.WordCounts.pors_attempts_eq ..).trans b3,
    (FloorStudy.WordCounts.fors_attempts_eq ..).trans b3⟩

#print axioms probe_card_packed
#print axioms probe_card_count
#print axioms probe_complement
#print axioms probe_zero_above
#print axioms probe_tail
#print axioms probe_ceiling
#print axioms probe_tail_exclusion
#print axioms probe_attempts
#print axioms probe_witnesses

end FloorStudy.WordCounts.Probe
