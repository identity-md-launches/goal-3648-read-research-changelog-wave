import FloorStudy.PorsExclusion20.Geometry
import FloorStudy.PorsExclusion20.LengthReasons

namespace FloorStudy.PorsExclusion20

/-- One q20 certificate length row. `kind = 0` is a closed radix tail;
`kind = 1` is one of the 48 lengths with explicit radices. -/
structure LengthRow where
  k : ℕ
  a : ℕ
  d : ℕ
  u : ℕ
  length : ℕ
  maxDeficit : ℕ
  kind : ℕ
  deriving DecidableEq

def LengthRow.key (r : LengthRow) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (r.k, r.a, r.d, r.u, r.length)

/-- Numeric obligations checked for every retained length row. -/
def LengthRow.Valid (r : LengthRow) : Prop :=
  147693 ≤ gasAt r.d r.u r.k r.a r.length (r.maxDeficit + 1) ∧
  (r.kind = 0 →
    10000000 < PorsBounds.slb r.d r.u r.k r.a r.length
      ((r.maxDeficit + (r.length - 1)).choose (r.length - 1))
      (minRadix r.length)) ∧
  r.kind ≤ 1

instance (r : LengthRow) : Decidable r.Valid := by
  unfold LengthRow.Valid
  infer_instance

/-- The data row and the generic bounds leave only an explicit-radix length. -/
theorem length_row_sound (r : LengthRow)
    {w s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 20 r.d r.u r.k r.a w r.length s m)
    (hg : PorsBounds.StrictGas 20
      (FloorStudy.porsBytes r.d r.u r.k m r.length)
      (FloorStudy.porsVerifier r.d r.u r.k m w r.length s))
    (hv : r.Valid) : r.kind = 1 := by
  by_contra hn
  have hkind : r.kind ≤ 1 := hv.2.2
  have hk : r.kind = 0 := by omega
  have hD := deficit_lt_of_gas_fail ha hg hv.1
  have hw := admissible_min_radix ha hg
  have hbad : ¬FloorStudy.PorsAdmissible 20 r.d r.u r.k r.a w r.length s m :=
    radix_reject (d := r.d) (u := r.u) (k := r.k) (a := r.a)
      (w := w) (l := r.length) (s := s) (m := m)
      hw (show PorsBounds.deficit w r.length s ≤ r.maxDeficit by omega)
      (hv.2.1 hk)
  exact hbad ha

end FloorStudy.PorsExclusion20
