import FloorStudy.ForsBounds.Main

namespace FloorStudy.ForsBounds

theorem probe_strict16_bytes {B H : ℕ} :
    StrictGas 16 B H → B ≤ 3187 := strict16_bytes

theorem probe_strict20_bytes {B H : ℕ} :
    StrictGas 20 B H → B ≤ 3692 := strict20_bytes

theorem probe_admissible_envelope {p d u k a z w l s : ℕ}
    (ha : FloorStudy.ForsAdmissible p d u k a z w l s) :
    z ≤ 22 ∧ deficit w l s ≤ 445 ∧ 19 ≤ l ∧ 243 ≤ l*w :=
  ⟨z_le_22 ha, deficit_le_445 ha, length_ge_19 ha, length_radix_ge_243 ha⟩

theorem probe_composition {p d u k a z w l s : ℕ}
    (ha : FloorStudy.ForsAdmissible p d u k a z w l s) :
    w^l ≤ 10000000 * (deficit w l s + (l - 1)).choose (l - 1) :=
  capacity_le_cap_compositions ha

theorem probe_strict_heights {d u k a z w l s : ℕ}
    (h16 : FloorStudy.ForsAdmissible 16 d u k a z w l s)
    (g16 : StrictGas 16 (FloorStudy.forsBytes d u k a l)
      (FloorStudy.forsVerifier d u k a w l s))
    (h20 : FloorStudy.ForsAdmissible 20 d u k a z w l s)
    (g20 : StrictGas 20 (FloorStudy.forsBytes d u k a l)
      (FloorStudy.forsVerifier d u k a w l s)) : d*u ≤ 72 ∧ d*u ≤ 84 :=
  ⟨strict16_height_le_72 h16 g16, strict20_height_le_84 h20 g20⟩

#print axioms probe_strict16_bytes
#print axioms probe_strict20_bytes
#print axioms probe_admissible_envelope
#print axioms probe_composition
#print axioms probe_strict_heights

end FloorStudy.ForsBounds
