import FloorStudy.PorsExclusion20.LeafData

namespace FloorStudy.PorsExclusion20

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def leafGas (r : LeafRow) : ℕ :=
  trackGas (porsBytes r.d r.u r.k r.chosen r.length)
    (1 + r.k + r.chosen + r.d*(r.deficit+2) + r.d*r.u)

def leafSign (r : LeafRow) : ℕ :=
  r.d * (2^r.u * (r.length*r.radix + 2) - 1 + r.attempts) +
    (3 * (r.k * 2^r.a) - 1) +
    2 * OctopusCounts.fastAttempts r.k r.a r.chosen

def leafSignMin (r : LeafRow) : ℕ :=
  r.d * (2^r.u * (r.length*r.radix + 2) - 1 + r.attempts) +
    (3 * (r.k * 2^r.a) - 1) + 2

/-- Exact WOTS work, followed by the reason recorded at each deficit leaf. -/
def LeafRow.NumericValid (r : LeafRow) : Prop :=
  WordCounts.ceilAttempts r.radix r.length r.deficit = r.attempts ∧
  (r.kind = 0 → 10000000 < leafSignMin r) ∧
  (r.kind = 1 → 147693 ≤ leafGas r ∨ 10000000 < leafSign r) ∧
  r.kind ≤ 1

instance (r : LeafRow) : Decidable r.NumericValid := by
  unfold LeafRow.NumericValid leafSignMin leafSign leafGas
  infer_instance

theorem leafRows_numeric : leafRows.all (fun r => decide r.NumericValid) = true := by
  decide +kernel

end FloorStudy.PorsExclusion20
