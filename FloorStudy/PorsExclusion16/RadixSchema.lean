import FloorStudy.PorsExclusion16.LengthCoverage

namespace FloorStudy.PorsExclusion16

/-- One of the 17 lengths with an explicit radix. The certificate has exactly
one explicit radix at each such length. -/
structure RadixRow where
  k : ℕ
  a : ℕ
  d : ℕ
  u : ℕ
  length : ℕ
  radix : ℕ
  minExcluded : ℕ
  maxDeficit : ℕ
  deriving DecidableEq

def RadixRow.key (r : RadixRow) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (r.k, r.a, r.d, r.u, r.length)

def RadixRow.Valid (r : RadixRow) : Prop :=
  minRadix r.length = r.radix ∧
  10000000 < PorsBounds.slb r.d r.u r.k r.a r.length
    ((r.maxDeficit + (r.length - 1)).choose (r.length - 1)) (r.radix + 1) ∧
  10000000 < PorsBounds.slb r.d r.u r.k r.a r.length
    ((r.minExcluded + (r.length - 1)).choose (r.length - 1)) r.radix ∧
  r.minExcluded < r.maxDeficit

instance (r : RadixRow) : Decidable r.Valid := by
  unfold RadixRow.Valid
  infer_instance

/-- A valid radix row leaves precisely its recorded radix and the finite
deficit interval `(minExcluded, maxDeficit]`. -/
theorem radix_row_sound (r : RadixRow) {w s m : ℕ}
    (ha : FloorStudy.PorsAdmissible 16 r.d r.u r.k r.a w r.length s m)
    (hg : PorsBounds.StrictGas 16
      (FloorStudy.porsBytes r.d r.u r.k m r.length)
      (FloorStudy.porsVerifier r.d r.u r.k m w r.length s))
    (hD : PorsBounds.deficit w r.length s ≤ r.maxDeficit)
    (hv : r.Valid) :
    w = r.radix ∧ r.minExcluded < PorsBounds.deficit w r.length s := by
  have hw : r.radix ≤ w := hv.1 ▸ admissible_min_radix ha hg
  have hupper : w < r.radix + 1 := by
    by_contra hn
    exact (radix_reject (d := r.d) (u := r.u) (k := r.k) (a := r.a)
      (w := w) (l := r.length) (s := s) (m := m)
      (by omega : r.radix + 1 ≤ w) hD hv.2.1) ha
  have hweq : w = r.radix := by omega
  have hlow : r.minExcluded < PorsBounds.deficit w r.length s := by
    by_contra hn
    exact (radix_reject (d := r.d) (u := r.u) (k := r.k) (a := r.a)
      (w := w) (l := r.length) (s := s) (m := m)
      (by omega : r.radix ≤ w)
      (by omega : PorsBounds.deficit w r.length s ≤ r.minExcluded)
      hv.2.2.1) ha
  exact ⟨hweq, hlow⟩

end FloorStudy.PorsExclusion16
