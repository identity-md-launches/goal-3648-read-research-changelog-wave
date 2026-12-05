import FloorStudy.PorsExclusion16.LeafData

namespace FloorStudy.PorsExclusion16

set_option maxRecDepth 100000

/-- Every strict candidate reaches exactly one of the finite deficit leaves. -/
theorem reaches_leaf {d u k a w l s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 16 d u k a w l s m)
    (hg : PorsBounds.StrictGas 16 (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s)) :
    ∃ r ∈ leafRows,
      r.key = (k,a,d,u,l,w,PorsBounds.deficit w l s) := by
  obtain ⟨q, hq, hkey, hw, hDlo, hDhi⟩ := reaches_leaf_interval ha hg
  have hD : PorsBounds.deficit w l s ∈
      List.range' (q.minExcluded + 1) (q.maxDeficit - q.minExcluded) :=
    List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hm : (k,a,d,u,l,w,PorsBounds.deficit w l s) ∈ possibleLeafKeys := by
    unfold possibleLeafKeys
    apply List.mem_flatMap.mpr
    refine ⟨q, hq, ?_⟩
    apply List.mem_map.mpr
    refine ⟨PorsBounds.deficit w l s, hD, ?_⟩
    have hk : q.k = k := congrArg Prod.fst hkey
    have hA : q.a = a := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1) hkey
    have hd : q.d = d := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1) hkey
    have hu : q.u = u := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1) hkey
    have hl : q.length = l := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2) hkey
    simp [hk, hA, hd, hu, hl, hw]
  rw [← leafRows_cover] at hm
  obtain ⟨r, hr, heq⟩ := List.mem_map.mp hm
  exact ⟨r, hr, heq⟩

end FloorStudy.PorsExclusion16
