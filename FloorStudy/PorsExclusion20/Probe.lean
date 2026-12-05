import FloorStudy.PorsExclusion20.Main

namespace FloorStudy.PorsExclusion20

set_option maxRecDepth 100000

theorem probe_gas_floor :
    ∀ d u k a w l s m : ℕ,
      FloorStudy.PorsAdmissible 20 d u k a w l s m →
      147693 ≤ FloorStudy.trackGas (FloorStudy.porsBytes d u k m l)
        (FloorStudy.porsVerifier d u k m w l s) :=
  gas_floor

theorem probe_dcap_tail (r : PairRow) {d u w l s m : ℕ}
    (hr : r ∈ pairRows) (hkind : r.reason = 4)
    (ha : FloorStudy.PorsAdmissible 20 d u r.k r.a w l s m)
    (hd : r.dcap < d) :
    ¬ PorsBounds.StrictGas 20 (FloorStudy.porsBytes d u r.k m l)
      (FloorStudy.porsVerifier d u r.k m w l s) :=
  split_dcap_reject r hr hkind ha hd

theorem probe_certificate_counts :
    pairRows.length = 4620 ∧
    lengthRows.length = 8998 ∧
    radixRows.length = 48 ∧
    leafRows.length = 267 ∧
    (leafRows.filter (fun r => r.kind == 1)).length = 91 := by
  decide +kernel

#print axioms probe_gas_floor
#print axioms probe_dcap_tail
#print axioms probe_certificate_counts

end FloorStudy.PorsExclusion20
