import FloorStudy.ForsRiskBounds.Interval
import FloorStudy.Model

/-!
# FORS directed-enclosure and corner interface

Internal proof component, preserving credit to Hrishikesh Huilgolkar for
`FloorStudy.Prior` and its exact `ForsRisk.risk`. Sources: security.sage and
costs.sage at nconsigny/EVM-SPHINCs-Parameters commit
00d4244949b27dd5e419d988037f55918b8aa7a6, and the prior certificates at
hrishikeshio/post-quantum-signatures commit 7022c7f96f20e2d224ebe1f016d4411ca336cdb1.

The eventual floor domain is 16-byte digests; q_s=2^p, p in {16,20}; all
positive d,u, h=d*u (including d=1); all k,a positive, z>=a; integer w>=2,
positive full-word lengths l with w^l>=2^128 and nonempty target-sum layers;
signing<=10000000 and raw H<=450. These are full-word lengths only, not
arbitrary partial-word WOTS encodings. The headline objective is
max(16B+round_even((36117580+194204H)/1000),40B). Calibrated Sage operations
and coefficients must not be confused with raw H. This module proves no
universal floor or domain coverage. It characterizes the study predicate,
not a full security reduction. Other targets own coverage and attainment.

`lower/upper s p h k a` are scaled rationals whose values are integers;
Python's risk_corners rows store [h,m,a,z,hex_lower], with m=k-1, s=2^512.
`CornerCertificate` checks the endpoint and strict inequality against the
exact model risk. Terminal rows use `least_secure_z`. The 220/264 corner
records and 1/25 terminal records themselves belong to exclusion targets.
-/

namespace FloorStudy.ForsRiskBounds
open _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e

/-- Exactly the security comparison used by the shared model. -/
def Secure (p h k a z : ℕ) : Prop := exactRisk (2^p) h k a * 2^128 ≤ (2:ℚ)^z

instance (p h k a z : ℕ) : Decidable (Secure p h k a z) := by
  unfold Secure
  infer_instance

/-- Equality is accepted; rejection must be strict. -/
theorem secure_iff (p h k a z : ℕ) :
    Secure p h k a z ↔ exactRisk (2^p) h k a ≤ (2:ℚ)^z/(2:ℚ)^128 := by
  unfold Secure
  exact (le_div_iff₀ (by positivity)).symm

theorem secure_mono_z {p h k a z Z : ℕ} (hz : z≤Z) (hs : Secure p h k a z) :
    Secure p h k a Z := hs.trans (pow_le_pow_right₀ (by norm_num) hz)

/-- Larger h,k,a are less risky. This is the exact prior coupling theorem. -/
theorem risk_antitone {q h H k K a A : ℕ} (hh : h≤H) (hk : k≤K) (ha : a≤A) :
    exactRisk q H K A ≤ exactRisk q h k a := ForsRisk.risk_antitone hh hk ha

/-- Strict rejection transfers from a less risky corner and a larger z. -/
theorem corner_implication {p h H k K a A z Z : ℕ}
    (hh : h≤H) (hk : k≤K) (ha : a≤A) (hz : z≤Z)
    (bad : (2:ℚ)^Z < exactRisk (2^p) H K A * 2^128) :
    ¬ Secure p h k a z := by
  intro safe
  have hr := mul_le_mul_of_nonneg_right (risk_antitone (q:=2^p) hh hk ha)
    (by positivity : (0:ℚ)≤2^128)
  have hp : (2:ℚ)^z ≤ (2:ℚ)^Z := pow_le_pow_right₀ (by norm_num) hz
  unfold Secure at safe
  linarith

/-- Any certified lower endpoint strictly above the threshold rejects. -/
theorem lower_reject {s p h k a z : ℕ} (hs : 0<s) (hk : 0<k)
    (test : (s:ℚ)*2^z < lower s p h k a * 2^128) :
    (2:ℚ)^z < exactRisk (2^p) h k a * 2^128 := by
  have hl := mul_le_mul_of_nonneg_right (lower_sound hs p h k a hk)
    (by positivity : (0:ℚ)≤2^128)
  have hp : (0:ℚ)<s := by exact_mod_cast hs
  nlinarith

/-- Upper endpoints certify security, including equality. -/
theorem upper_secure {s p h k a z : ℕ} (hs : 0<s) (hk : 2≤k)
    (test : upper s p h k a * 2^128 ≤ (s:ℚ)*2^z) : Secure p h k a z := by
  have hu := mul_le_mul_of_nonneg_right (upper_sound hs p h k a hk)
    (by positivity : (0:ℚ)≤2^128)
  have hp : (0:ℚ)<s := by exact_mod_cast hs
  unfold Secure
  nlinarith

/-- Schema for one Python [h,m,a,z,hex_lower] record; low is decoded as a Nat.
Using <= rather than equality permits a deliberately weakened enclosure. -/
def CornerCertificate (s p h m a z low : ℕ) : Prop :=
  0<s ∧ 0<m ∧ (low:ℚ) ≤ lower s p h (m+1) a ∧
    s*2^z < low*2^128

instance (s p h m a z low : ℕ) : Decidable (CornerCertificate s p h m a z low) := by
  unfold CornerCertificate
  infer_instance

/-- Kernel-check a corner record, then reject any point it dominates.
The replay.py coordinates are (h,k-1,a,z), hence the explicit hk positivity. -/
theorem corner_certificate {s p H m A Z low h k a z : ℕ}
    (cert : CornerCertificate s p H m A Z low)
    (hk : 0<k) (hh : h≤H) (hm : k-1≤m) (ha : a≤A) (hz : z≤Z) :
    ¬ Secure p h k a z := by
  rcases cert with ⟨hs,_,hl,ht⟩
  have htq : (s:ℚ)*2^Z < (low:ℚ)*2^128 := by exact_mod_cast ht
  have hbad := lower_reject hs (show 0<m+1 by omega)
    (lt_of_lt_of_le htq (mul_le_mul_of_nonneg_right hl (by positivity)))
  exact corner_implication hh (by omega) ha hz hbad

/-- A terminal interval proves the exact least secure z, for all z>=a.
No enumeration of z or floating point cutoff is trusted. -/
theorem least_secure_z {s p h k a z : ℕ} (hs : 0<s) (hk : 2≤k) (_haz : a≤z)
    (at_z : upper s p h k a * 2^128 ≤ (s:ℚ)*2^z)
    (below : z=a ∨ (s:ℚ)*2^(z-1) < lower s p h k a * 2^128) :
    ∀ t : ℕ, a≤t → (Secure p h k a t ↔ z≤t) := by
  have safe := upper_secure hs hk at_z
  intro t hat
  constructor
  · intro ht
    by_contra hzt
    have htz : t≤z-1 := by omega
    rcases below with he | hb
    · omega
    · exact corner_implication (le_refl h) (le_refl k) (le_refl a) htz
        (lower_reject hs (by omega) hb) ht
  · intro hzt
    exact secure_mono_z hzt safe

/-- Terminal schema: recorded dyadic endpoints may be weaker than our interval.
At z=a there is no permitted predecessor; otherwise z-1 must strictly fail. -/
def TerminalCertificate (s p h k a z low high : ℕ) : Prop :=
  0<s ∧ 2≤k ∧ a≤z ∧ (low:ℚ)≤lower s p h k a ∧
    upper s p h k a≤(high:ℚ) ∧ high*2^128≤s*2^z ∧
    (z=a ∨ s*2^(z-1)<low*2^128)

instance (s p h k a z low high : ℕ) :
    Decidable (TerminalCertificate s p h k a z low high) := by
  unfold TerminalCertificate
  infer_instance

/-- Replay a terminal's encoded lower/upper boundaries against the exact risk. -/
theorem terminal_certificate {s p h k a z low high : ℕ}
    (cert : TerminalCertificate s p h k a z low high) :
    ∀ t : ℕ, a≤t → (Secure p h k a t ↔ z≤t) := by
  rcases cert with ⟨hs,hk,haz,hl,hu,ht,hb⟩
  have htq : (high:ℚ)*2^128 ≤ (s:ℚ)*2^z := by exact_mod_cast ht
  apply least_secure_z hs hk haz
  · exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans htq
  · rcases hb with he|hb
    · exact Or.inl he
    · right
      have hbq : (s:ℚ)*2^(z-1) < (low:ℚ)*2^128 := by exact_mod_cast hb
      exact hbq.trans_le (mul_le_mul_of_nonneg_right hl (by positivity))

/-- k=1 exclusion from the corrected r>=1 expectation. The condition h+z<128
is the coarse exponent check performed by replay.py. -/
theorem k1_effective_reject {q h a z : ℕ} (hq : 1≤q) (hz : h+z<128) :
    (2:ℚ)^z < effectiveRisk q h 1 a * 2^128 := by
  have hl := effective_one_lower hq h a
  have hp : (2:ℚ)^(h+z) < (2:ℚ)^128 := by
    exact pow_lt_pow_right₀ (by norm_num) hz
  rw [pow_add] at hp
  have hs : (2:ℚ)^z < (1/(2:ℚ)^h)*2^128 := by
    apply (mul_lt_mul_iff_right₀ (by positivity : (0:ℚ)<(2:ℚ)^h)).mp
    calc
      (2:ℚ)^h * 2^z < 2^128 := hp
      _ = (2:ℚ)^h*(1/(2:ℚ)^h*2^128) := by field_simp
  exact hs.trans_le (mul_le_mul_of_nonneg_right hl (by positivity))

/-- The same k=1 coarse exclusion is sound for the shared model's prior risk. -/
theorem k1_reject {p h a z : ℕ} (hz : h+z<128) : ¬ Secure p h 1 a z := by
  intro safe
  have bad := k1_effective_reject (q:=2^p) Nat.one_le_two_pow hz (a:=a)
  have hi := mul_le_mul_of_nonneg_right (effective_le_exact (2^p) h 1 a)
    (by positivity : (0:ℚ)≤2^128)
  unfold Secure at safe
  linarith

/-- Direct bridge to the shared admissibility predicate. -/
theorem admissible_secure {p d u k a z w l v : ℕ}
    (ha : FloorStudy.ForsAdmissible p d u k a z w l v) :
    Secure p (d*u) k a z := by
  rcases ha with ⟨_,_,_,_,_,_,_,_,_,_,_,risk⟩
  exact risk

/-- Any rejected corner excludes the corresponding shared-model tuple. -/
theorem corner_not_admissible {s p H m A Z low d u k a z w l v : ℕ}
    (cert : CornerCertificate s p H m A Z low)
    (hk : 0<k) (hh : d*u≤H) (hm : k-1≤m) (ha : a≤A) (hz : z≤Z) :
    ¬ FloorStudy.ForsAdmissible p d u k a z w l v := by
  intro hadm
  exact corner_certificate cert hk hh hm ha hz (admissible_secure hadm)

end FloorStudy.ForsRiskBounds
