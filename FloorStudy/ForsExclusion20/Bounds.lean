import FloorStudy.ForsBounds.Main
import FloorStudy.ForsRows20.Main

namespace FloorStudy.ForsExclusion20

open ForsBounds ForsRows20 ForsRiskBounds
open _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e

def fixed (d u k a z product : ℕ) : ℕ :=
  d * (2^u * (product + 2) - 1) + (k-1)*(3*2^a-1) + 1 + 2*2^z

def budget (d u k a z product : ℕ) : ℕ :=
  (10000000 - fixed d u k a z product) / d

def maxLength (d u k a : ℕ) : ℕ :=
  (3692 - forsBytes d u k a 0) / (16*d)

def hashes (d u k a e : ℕ) : ℕ :=
  2 + d*u + (k-1)*(a+1) + d*(e+2)

/-- At this odd cutoff the residual execution budget is always odd. -/
def hashLimit (B : ℕ) : ℕ :=
  min 450 ((147693000 - (16000*B + 36118080)) / 194204)

def deficitLimit (d u k a l : ℕ) : ℕ :=
  (hashLimit (forsBytes d u k a l) - (2 + d*u + (k-1)*(a+1))) / d - 2

theorem gas_hashLimit {B H : ℕ} (hg : StrictGas 20 B H) (hv : H ≤ 450) :
    H ≤ hashLimit B := by
  change headlineGas B H < 147693 at hg
  rw [headlineGas_lt_iff_bounds] at hg
  unfold execNum at hg
  unfold hashLimit
  rw [le_min_iff, Nat.le_div_iff_mul_le (by decide)]
  rcases hg.2 with h | ⟨h, _⟩ <;> exact ⟨hv, by omega⟩

theorem bytes_mono (d u k a : ℕ) : Monotone (forsBytes d u k a) := by
  intro l L h
  have := Nat.mul_le_mul_left d h
  unfold forsBytes ForsRisk.forsBytes
  omega

theorem length_bound {d u k a l : ℕ} (hd : 0 < d)
    (hb : forsBytes d u k a l ≤ 3692) : l ≤ maxLength d u k a := by
  unfold maxLength
  rw [Nat.le_div_iff_mul_le (by omega)]
  unfold forsBytes ForsRisk.forsBytes at *
  simp only [Nat.mul_zero, Nat.add_zero]
  rw [show l * (16*d) = 16*(d*l) by ring]
  omega

theorem deficit_bound {d u k a w l s L : ℕ} (hd : 0 < d) (hL : L ≤ l)
    (hg : StrictGas 20 (forsBytes d u k a l) (forsVerifier d u k a w l s))
    (hv : forsVerifier d u k a w l s ≤ 450) :
    deficit w l s ≤ deficitLimit d u k a L := by
  have h := gas_hashLimit hg hv
  have hb := bytes_mono d u k a hL
  have hm : hashLimit (forsBytes d u k a l) ≤ hashLimit (forsBytes d u k a L) := by
    unfold hashLimit
    exact min_le_min le_rfl (Nat.div_le_div_right (by omega))
  have hv' : hashes d u k a (deficit w l s) ≤ hashLimit (forsBytes d u k a L) :=
    h.trans hm
  unfold hashes at hv'
  unfold deficitLimit
  have hdiv : deficit w l s + 2 ≤
      (hashLimit (forsBytes d u k a L) - (2 + d*u + (k-1)*(a+1))) / d := by
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
    omega
  omega

theorem fixed_mono {d u k a z z' p p' : ℕ} (hz : z ≤ z') (hp : p ≤ p') :
    fixed d u k a z p ≤ fixed d u k a z' p' := by
  have hpow : 2^z ≤ 2^z' := Nat.pow_le_pow_right (by decide) hz
  have hm := Nat.mul_le_mul_left d (Nat.sub_le_sub_right
    (Nat.mul_le_mul_left (2^u) (Nat.add_le_add_right hp 2)) 1)
  unfold fixed
  omega

theorem attempts_budget {d u k a z w l s z₀ p : ℕ} (hd : 0 < d)
    (hz : z₀ ≤ z) (hp : p ≤ l*w)
    (hs : forsSigning d u k a z w l s ≤ 10000000) :
    PorsRadix.attempts w l s ≤ budget d u k a z₀ p ∧
    fixed d u k a z₀ p + d * PorsRadix.attempts w l s ≤ 10000000 := by
  have hm := fixed_mono (d := d) (u := u) (k := k) (a := a) hz hp
  unfold forsSigning ForsRisk.forsSign at hs
  rw [Nat.mul_add] at hs
  unfold fixed at hm
  have hc : fixed d u k a z₀ p + d * PorsRadix.attempts w l s ≤ 10000000 := by
    unfold fixed
    omega
  refine ⟨?_, hc⟩
  unfold budget
  rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
  omega

theorem compositions_mono {e E n N : ℕ} (he : e ≤ E) (hn : n ≤ N) :
    (e+n).choose n ≤ (E+N).choose N := by
  calc
    (e+n).choose n ≤ (E+n).choose n := Nat.choose_le_choose _ (by omega)
    _ = (E+n).choose E := Nat.choose_symm_add.symm
    _ ≤ (E+N).choose E := Nat.choose_le_choose _ (by omega)
    _ = (E+N).choose N := Nat.choose_symm_add

theorem radix_composition {w l s A E L : ℕ} (hl : 0 < l)
    (live : 0 < Fintype.card (PorsRadix.layer w l s))
    (ha : PorsRadix.attempts w l s ≤ A) (he : deficit w l s ≤ E) (hL : l ≤ L) :
    w^l ≤ A * (E + (L-1)).choose (L-1) :=
  (capacity_le_attempts_mul_card live).trans
    (Nat.mul_le_mul ha ((layer_le_compositions hl).trans
      (compositions_mono he (Nat.sub_le_sub_right hL 1))))

theorem attempts_pos {w l s : ℕ} (cap : 2^128 ≤ w^l)
    (live : 0 < Fintype.card (PorsRadix.layer w l s)) :
    1 ≤ PorsRadix.attempts w l s := by
  have h := capacity_le_attempts_mul_card live
  by_contra hn
  have hz : PorsRadix.attempts w l s = 0 := by omega
  rw [hz, Nat.zero_mul] at h
  omega

/-- Evaluate composition counts by the factorial identity. -/
def compositions (e n : ℕ) : ℕ :=
  (e+n).factorial / (e.factorial * n.factorial)

theorem compositions_eq (e n : ℕ) : compositions e n = (e+n).choose n := by
  unfold compositions
  have h := Nat.choose_mul_factorial_mul_factorial (n := e+n) (k := n) (by omega)
  rw [show e+n-n = e by omega, Nat.mul_assoc, Nat.mul_comm n.factorial] at h
  rw [← h, Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))]

end FloorStudy.ForsExclusion20
