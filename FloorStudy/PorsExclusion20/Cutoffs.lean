import FloorStudy.PorsExclusion20.PairData

namespace FloorStudy.PorsExclusion20

set_option maxRecDepth 100000

/-- Each of the certificate's 386 split-pair `d` cutoffs fails gas at its
successor, even at height one, zero deficit, earliest chooser output and the
minimum admissible full-word length. -/
theorem split_dcap_checked :
    (pairRows.filter (fun r => r.reason == 4)).all
      (fun r => decide (147693 ≤ gasBase (r.dcap + 1) 1 r.k r.a 19)) = true := by
  decide +kernel

theorem split_dcap_reject (r : PairRow) {d u w l s m : ℕ}
    (hr : r ∈ pairRows) (hkind : r.reason = 4)
    (ha : FloorStudy.PorsAdmissible 20 d u r.k r.a w l s m)
    (hd : r.dcap < d) :
    ¬ PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u r.k m l)
      (FloorStudy.porsVerifier d u r.k m w l s) := by
  have hm : r ∈ pairRows.filter (fun q => q.reason == 4) :=
    List.mem_filter.mpr ⟨hr, by simp [hkind]⟩
  have hf : 147693 ≤ gasBase (r.dcap + 1) 1 r.k r.a 19 :=
    of_decide_eq_true (List.all_eq_true.mp split_dcap_checked r hm)
  exact gas_reject ha (by omega) ha.2.1 le_rfl le_rfl
    (PorsBounds.length_ge_19 ha) hf

end FloorStudy.PorsExclusion20
