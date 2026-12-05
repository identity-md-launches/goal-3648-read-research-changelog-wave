import FloorStudy.PorsExclusion20.PairData

namespace FloorStudy.PorsExclusion20

set_option maxRecDepth 100000

private theorem pair_reason_bound :
    pairRows.all (fun r => decide (r.reason ≤ 4)) = true := by
  decide +kernel

/-- Every strict-gas admissible point reaches a risk or split certificate row.
The ordered row list certifies complete coverage of the original geometry domain. -/
theorem reaches_risk_or_split {d u k a w l s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hg : PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s)) :
    ∃ r ∈ pairRows, r.k = k ∧ r.a = a ∧ (r.reason = 3 ∨ r.reason = 4) := by
  obtain ⟨_, hkm, _, _, _, hA, _, _, _, _, _, _⟩ := PorsBounds.strict20_envelope ha hg
  have hk : 1 ≤ k := ha.2.2.1
  have hkmax : k ≤ 220 := by omega
  have hapos : 1 ≤ a := ha.2.2.2.1
  have hdom : (k,a) ∈ pairDomain := by
    unfold pairDomain
    apply List.mem_flatMap.mpr
    refine ⟨k, List.mem_range'_1.mpr ⟨hk, by omega⟩, ?_⟩
    exact List.mem_map.mpr ⟨a, List.mem_range'_1.mpr ⟨hapos, by omega⟩, rfl⟩
  rw [← pairRows_cover] at hdom
  obtain ⟨r, hr, hpair⟩ := List.mem_map.mp hdom
  have hkrow : r.k = k := congrArg Prod.fst hpair
  have harow : r.a = a := congrArg Prod.snd hpair
  have hrbound : r.reason ≤ 4 :=
    of_decide_eq_true (List.all_eq_true.mp pair_reason_bound r hr)
  have hre : r.reason = 0 ∨ r.reason = 1 ∨ r.reason = 2 ∨
      r.reason = 3 ∨ r.reason = 4 := by omega
  rcases hre with h0 | h1 | h2 | h3 | h4
  · have hm : (k,a) ∈ gasRows := by
      rw [← pairRows_gas]
      exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [h0]⟩,
        by simp [hkrow, harow]⟩
    exact False.elim ((gas_row_reject ha hm) hg)
  · have hm : (k,a) ∈ signRows := by
      rw [← pairRows_sign]
      exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [h1]⟩,
        by simp [hkrow, harow]⟩
    exact False.elim ((sign_row_reject hm) ha)
  · have hm : (k,a) ∈ emptyRows := by
      rw [← pairRows_chooser]
      exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [h2]⟩,
        by simp [hkrow, harow]⟩
    exact False.elim ((empty_row_reject hm emptyRows_checked) ha)
  · exact ⟨r, hr, hkrow, harow, Or.inl h3⟩
  · exact ⟨r, hr, hkrow, harow, Or.inr h4⟩

end FloorStudy.PorsExclusion20
