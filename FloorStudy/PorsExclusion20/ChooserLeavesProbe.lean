import FloorStudy.PorsExclusion20.ChooserLeaves

namespace FloorStudy.PorsExclusion20

theorem probe_leafRows_chooser :
    leafRows.all (fun r => decide r.ChooserValid) = true :=
  leafRows_chooser

theorem probe_leaf_chosen (r : LeafRow) {s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 r.d r.u r.k r.a r.radix r.length s m)
    (hD : PorsBounds.deficit r.radix r.length s = r.deficit)
    (hnumeric : r.NumericValid) (hchooser : r.ChooserValid)
    (hkind : r.kind = 1) : m = r.chosen :=
  leaf_chosen r ha hD hnumeric hchooser hkind

#print axioms probe_leafRows_chooser
#print axioms probe_leaf_chosen

end FloorStudy.PorsExclusion20
