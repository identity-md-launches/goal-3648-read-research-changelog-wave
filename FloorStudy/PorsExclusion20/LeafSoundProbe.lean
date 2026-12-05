import FloorStudy.PorsExclusion20.LeafSound

namespace FloorStudy.PorsExclusion20

theorem probe_sign_leaf (r : LeafRow) {s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 r.d r.u r.k r.a r.radix r.length s m)
    (hD : PorsBounds.deficit r.radix r.length s = r.deficit)
    (hv : r.NumericValid) (hkind : r.kind = 0) : False :=
  sign_leaf_reject r ha hD hv hkind

theorem probe_exact_leaf (r : LeafRow) {s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 r.d r.u r.k r.a r.radix r.length s m)
    (hg : PorsBounds.StrictGas 20
      (FloorStudy.porsBytes r.d r.u r.k m r.length)
      (FloorStudy.porsVerifier r.d r.u r.k m r.radix r.length s))
    (hD : PorsBounds.deficit r.radix r.length s = r.deficit)
    (hm : m = r.chosen)
    (hv : r.NumericValid) (hkind : r.kind = 1) : False :=
  exact_leaf_reject r ha hg hD hm hv hkind

#print axioms probe_sign_leaf
#print axioms probe_exact_leaf

end FloorStudy.PorsExclusion20
