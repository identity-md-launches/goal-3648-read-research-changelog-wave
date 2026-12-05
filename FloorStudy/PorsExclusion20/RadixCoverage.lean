import FloorStudy.PorsExclusion20.RadixData

namespace FloorStudy.PorsExclusion20

set_option maxRecDepth 100000

/-- Every strict point reaches one of the 267 finite deficit leaves, through
one of the 48 checked explicit-radix records. -/
theorem reaches_leaf_interval {d u k a w l s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hg : PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s)) :
    ∃ r ∈ radixRows, r.key = (k,a,d,u,l) ∧ w = r.radix ∧
      r.minExcluded < PorsBounds.deficit w l s ∧
      PorsBounds.deficit w l s ≤ r.maxDeficit := by
  obtain ⟨q, hq, hkey, hkind⟩ := reaches_radix_length ha hg
  have hfiltered : q ∈ lengthRows.filter (fun r => r.kind == 1) :=
    List.mem_filter.mpr ⟨hq, by simp [hkind]⟩
  have hpair : (q.key,q.maxDeficit) ∈
      (lengthRows.filter (fun r => r.kind == 1)).map
        (fun r => (r.key,r.maxDeficit)) :=
    List.mem_map.mpr ⟨q, hfiltered, rfl⟩
  rw [radixRows_match] at hpair
  obtain ⟨r, hr, hrow⟩ := List.mem_map.mp hpair
  have hkey' : r.key = (k,a,d,u,l) :=
    (congrArg Prod.fst hrow).trans hkey
  have hDm : r.maxDeficit = q.maxDeficit := congrArg Prod.snd hrow
  have hk : r.k = k := congrArg Prod.fst hkey'
  have hA : r.a = a := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1) hkey'
  have hd : r.d = d := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1) hkey'
  have hu : r.u = u := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1) hkey'
  have hlen : r.length = l := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2) hkey'
  have hqk : q.k = k := congrArg Prod.fst hkey
  have hqA : q.a = a := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1) hkey
  have hqd : q.d = d := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1) hkey
  have hqu : q.u = u := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1) hkey
  have hql : q.length = l := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2) hkey
  have hqv : q.Valid :=
    of_decide_eq_true (List.all_eq_true.mp lengthRows_checked q hq)
  have hDq : PorsBounds.deficit w l s ≤ q.maxDeficit := by
    have hlt : PorsBounds.deficit w q.length s < q.maxDeficit + 1 :=
      deficit_lt_of_gas_fail
        (by simpa [hqk,hqA,hqd,hqu,hql] using ha)
        (by simpa [hqk,hqA,hqd,hqu,hql] using hg) hqv.1
    simpa [hql] using (show PorsBounds.deficit w q.length s ≤ q.maxDeficit by omega)
  have hDr : PorsBounds.deficit w r.length s ≤ r.maxDeficit := by
    simpa [hlen,hDm] using hDq
  have hv : r.Valid :=
    of_decide_eq_true (List.all_eq_true.mp radixRows_checked r hr)
  have hrr := radix_row_sound r
    (by simpa [hk,hA,hd,hu,hlen] using ha)
    (by simpa [hk,hA,hd,hu,hlen] using hg) hDr hv
  exact ⟨r, hr, hkey', hrr.1, by simpa [hlen] using hrr.2,
    by simpa [hlen] using hDr⟩

end FloorStudy.PorsExclusion20
