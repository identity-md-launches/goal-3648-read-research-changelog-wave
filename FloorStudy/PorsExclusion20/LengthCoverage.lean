import FloorStudy.PorsExclusion20.LengthLow
import FloorStudy.PorsExclusion20.LengthMid
import FloorStudy.PorsExclusion20.LengthHigh

namespace FloorStudy.PorsExclusion20

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def lengthRows : List LengthRow :=
  lengthLowRows ++ lengthMidRows ++ lengthHighRows

/-- Compute the retained length keys directly from the 1,140 geometry survivors.
A strict point has to pass gas at zero deficit, so this is a finite exhaustive
list despite the original unbounded length domain. -/
def possibleLengthKeys : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  lengthShapes.flatMap fun q =>
    (List.range' 19 208).filterMap fun l =>
      if decide (gasAt q.2.2.1 q.2.2.2 q.1 q.2.1 l 0 < 147693) then
        some (q.1, q.2.1, q.2.2.1, q.2.2.2, l)
      else none

/-- The 8,998 retained length records match the direct gas filter exactly. -/
theorem lengthRows_cover : lengthRows.map LengthRow.key = possibleLengthKeys := by
  decide +kernel

theorem lengthRows_checked : lengthRows.all (fun r => decide r.Valid) = true := by
  simp [lengthRows, List.all_append, lengthLowRows_checked,
    lengthMidRows_checked, lengthHighRows_checked]

/-- Every strict point reaches one of the 48 explicit-radix length records. -/
theorem reaches_radix_length {d u k a w l s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 d u k a w l s m)
    (hg : PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s)) :
    ∃ r ∈ lengthRows, r.key = (k,a,d,u,l) ∧ r.kind = 1 := by
  have hshape := reaches_length_shape ha hg
  have hl := PorsBounds.length_ge_19 ha
  have hL := (PorsBounds.strict20_envelope ha hg).2.2.2.1
  have hgas : gasAt d u k a l 0 < 147693 := by
    by_contra hn
    exact (gas_deficit_reject ha (Nat.zero_le _) (by omega)) hg
  have hkey : (k,a,d,u,l) ∈ possibleLengthKeys := by
    unfold possibleLengthKeys
    apply List.mem_flatMap.mpr
    refine ⟨(k,a,d,u), hshape, ?_⟩
    apply List.mem_filterMap.mpr
    refine ⟨l, List.mem_range'_1.mpr ⟨hl, by omega⟩, ?_⟩
    simp [hgas]
  rw [← lengthRows_cover] at hkey
  obtain ⟨r, hr, heq⟩ := List.mem_map.mp hkey
  have hk : r.k = k := congrArg Prod.fst heq
  have hA : r.a = a := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1) heq
  have hd : r.d = d := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1) heq
  have hu : r.u = u := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1) heq
  have hlen : r.length = l := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2) heq
  have hadm : FloorStudy.PorsAdmissible 20 r.d r.u r.k r.a w r.length s m := by
    simpa [hk, hA, hd, hu, hlen] using ha
  have hstrict : PorsBounds.StrictGas 20
      (FloorStudy.porsBytes r.d r.u r.k m r.length)
      (FloorStudy.porsVerifier r.d r.u r.k m w r.length s) := by
    simpa [hk, hA, hd, hu, hlen] using hg
  have hvalid : r.Valid :=
    of_decide_eq_true (List.all_eq_true.mp lengthRows_checked r hr)
  exact ⟨r, hr, heq, length_row_sound r hadm hstrict hvalid⟩

end FloorStudy.PorsExclusion20
