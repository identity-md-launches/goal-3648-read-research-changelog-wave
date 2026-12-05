import FloorStudy.PorsExclusion20.LeafNumeric

namespace FloorStudy.PorsExclusion20

open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd
open _root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85

/-- Exact WOTS work closes every `sign_exact` deficit leaf, independently of
the chooser's output. -/
theorem sign_leaf_reject (r : LeafRow) {s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 r.d r.u r.k r.a r.radix r.length s m)
    (hD : PorsBounds.deficit r.radix r.length s = r.deficit)
    (hv : r.NumericValid) (hkind : r.kind = 0) : False := by
  have hatt := attempts_eq_of_deficit ha.2.2.2.2.2.2.2.1 hD hv.1
  have hs := PorsBounds.signer_lower ha
  rw [hatt] at hs
  change leafSignMin r ≤ 10000000 at hs
  exact (not_lt_of_ge hs) (hv.2.1 hkind)

/-- Once the exact chooser output is known, the recorded gas or signer
calculation closes each remaining leaf. -/
theorem exact_leaf_reject (r : LeafRow) {s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 r.d r.u r.k r.a r.radix r.length s m)
    (hg : PorsBounds.StrictGas 20
      (FloorStudy.porsBytes r.d r.u r.k m r.length)
      (FloorStudy.porsVerifier r.d r.u r.k m r.radix r.length s))
    (hD : PorsBounds.deficit r.radix r.length s = r.deficit)
    (hm : m = r.chosen)
    (hv : r.NumericValid) (hkind : r.kind = 1) : False := by
  have hatt := attempts_eq_of_deficit ha.2.2.2.2.2.2.2.1 hD hv.1
  rcases hv.2.2.1 hkind with hgas | hsign
  · have heq : FloorStudy.trackGas (FloorStudy.porsBytes r.d r.u r.k m r.length)
        (FloorStudy.porsVerifier r.d r.u r.k m r.radix r.length s) = leafGas r := by
      rw [PorsBounds.verifier_eq, hD, hm]
      rfl
    change FloorStudy.trackGas (FloorStudy.porsBytes r.d r.u r.k m r.length)
      (FloorStudy.porsVerifier r.d r.u r.k m r.radix r.length s) < 147693 at hg
    rw [heq] at hg
    omega
  · have hs : FloorStudy.porsSigning r.d r.u r.k r.a r.radix r.length s m ≤ 10000000 :=
      ha.2.2.2.2.2.2.2.2.2.1
    rw [PorsBounds.signing_eq, hatt, hm] at hs
    unfold PorsBounds.work FloorStudy.porsTree at hs
    rw [OctopusCounts.cost_eq_fast] at hs
    change leafSign r ≤ 10000000 at hs
    omega

end FloorStudy.PorsExclusion20
