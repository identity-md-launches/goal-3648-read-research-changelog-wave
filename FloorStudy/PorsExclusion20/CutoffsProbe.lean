import FloorStudy.PorsExclusion20.Cutoffs

namespace FloorStudy.PorsExclusion20

theorem probe_split_dcap (r : PairRow) {d u w l s m : ℕ}
    (hr : r ∈ pairRows) (hkind : r.reason = 4)
    (ha : FloorStudy.PorsAdmissible 20 d u r.k r.a w l s m)
    (hd : r.dcap < d) :
    ¬ PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u r.k m l)
      (FloorStudy.porsVerifier d u r.k m w l s) :=
  split_dcap_reject r hr hkind ha hd

#print axioms probe_split_dcap

end FloorStudy.PorsExclusion20
