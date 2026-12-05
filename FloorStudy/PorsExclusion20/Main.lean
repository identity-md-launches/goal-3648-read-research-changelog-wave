import FloorStudy.PorsExclusion20.LeafCoverage
import FloorStudy.PorsExclusion20.LeafSound
import FloorStudy.PorsExclusion20.ChooserLeaves
import FloorStudy.PorsExclusion20.Cutoffs

namespace FloorStudy.PorsExclusion20

/-- Exact q20 PORS+FP gas floor for the unchanged study predicate, over every
hypertree divisor (including d = 1), full-word WOTS radix and length, FORS
geometry, digit sum and modeled chooser. This characterizes the study's
predicate, not a full security reduction. -/
theorem gas_floor (d u k a w l s m : ℕ)
    (ha : FloorStudy.PorsAdmissible 20 d u k a w l s m) :
    147693 ≤ FloorStudy.trackGas (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s) := by
  by_contra hn
  have hg : PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s) := Nat.lt_of_not_ge hn
  obtain ⟨r, hr, hkey⟩ := reaches_leaf ha hg
  have hk : r.k = k := congrArg Prod.fst hkey
  have hA : r.a = a := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.1) hkey
  have hd : r.d = d := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.1) hkey
  have hu : r.u = u := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.1) hkey
  have hl : r.length = l := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.1) hkey
  have hw : r.radix = w := congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.2.1) hkey
  have hD : r.deficit = PorsBounds.deficit w l s :=
    congrArg (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => x.2.2.2.2.2.2) hkey
  have hadm : FloorStudy.PorsAdmissible 20 r.d r.u r.k r.a r.radix r.length s m := by
    simpa [hk,hA,hd,hu,hl,hw] using ha
  have hstrict : PorsBounds.StrictGas 20
      (FloorStudy.porsBytes r.d r.u r.k m r.length)
      (FloorStudy.porsVerifier r.d r.u r.k m r.radix r.length s) := by
    simpa [hk,hA,hd,hu,hl,hw] using hg
  have hdef : PorsBounds.deficit r.radix r.length s = r.deficit := by
    simpa [hw,hl] using hD.symm
  have hnum : r.NumericValid :=
    of_decide_eq_true (List.all_eq_true.mp leafRows_numeric r hr)
  have hch : r.ChooserValid :=
    of_decide_eq_true (List.all_eq_true.mp leafRows_chooser r hr)
  by_cases hk0 : r.kind = 0
  · exact sign_leaf_reject r hadm hdef hnum hk0
  · have hk1 : r.kind = 1 := by
      have hbound := hnum.2.2.2
      omega
    have hm := leaf_chosen r hadm hdef hnum hch hk1
    exact exact_leaf_reject r hadm hstrict hdef hm hnum hk1

end FloorStudy.PorsExclusion20
