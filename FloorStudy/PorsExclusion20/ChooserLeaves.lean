import FloorStudy.PorsExclusion20.ChooserFast
import FloorStudy.PorsExclusion20.LeafNumeric

namespace FloorStudy.PorsExclusion20

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The 91 exact leaves certify the first accepted cutoff, including the
absence of acceptance at every earlier cutoff in the 20-step window. -/
def LeafRow.ChooserValid (r : LeafRow) : Prop :=
  r.kind = 1 →
    PorsBounds.start r.k r.a ≤ r.chosen ∧
    r.chosen ≤ PorsBounds.start r.k r.a + 19 ∧
    (List.range' (PorsBounds.start r.k r.a)
      (r.chosen - PorsBounds.start r.k r.a)).all
      (fun j => decide (¬ fastAccept r.d r.u r.k r.a r.radix r.length r.attempts j)) = true ∧
    fastAccept r.d r.u r.k r.a r.radix r.length r.attempts r.chosen

instance (r : LeafRow) : Decidable r.ChooserValid := by
  unfold LeafRow.ChooserValid
  infer_instance

theorem leafRows_chooser : leafRows.all (fun r => decide r.ChooserValid) = true := by
  decide +kernel

theorem leaf_chosen (r : LeafRow) {s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 r.d r.u r.k r.a r.radix r.length s m)
    (hD : PorsBounds.deficit r.radix r.length s = r.deficit)
    (hnumeric : r.NumericValid) (hchooser : r.ChooserValid)
    (hkind : r.kind = 1) : m = r.chosen := by
  have hatt := attempts_eq_of_deficit ha.2.2.2.2.2.2.2.1 hD hnumeric.1
  obtain ⟨hstart, hend, hnone, haccept⟩ := hchooser hkind
  have hacc : PorsBounds.acc r.d r.u r.k r.a r.radix r.length s r.chosen :=
    (accepts_iff_fast hatt).mpr haccept
  have hmle : m ≤ r.chosen := PorsBounds.le_of_accept ha hstart hacc
  have hmge : r.chosen ≤ m := by
    apply chosen_ge ha hend
    intro j hj hjm
    have hmem : j ∈ List.range' (PorsBounds.start r.k r.a)
        (r.chosen - PorsBounds.start r.k r.a) :=
      List.mem_range'_1.mpr ⟨hj, by omega⟩
    have hfast : ¬fastAccept r.d r.u r.k r.a r.radix r.length r.attempts j :=
      of_decide_eq_true (List.all_eq_true.mp hnone j hmem)
    exact fun hac => hfast ((accepts_iff_fast hatt).mp hac)
  omega

end FloorStudy.PorsExclusion20
