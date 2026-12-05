import FloorStudy.Prior

/-!
# Kernel-evaluable Octopus counts

`PorsCdf.count (PorsModel.tree k a) k m` is defined by filtering the (exponentially long)
list `choices` of the Octopus tree, so it cannot be evaluated directly.  This file defines a
fast evaluator `fastCount k a m` that packs the tree's choice polynomial modulo a cut
(`PorsOctopus.pack`), but follows the left-filled `PorsModel.grow` recursion directly and
uses `PorsOctopus.perfect` (one join per level) for every full subtree.  It is a closed
natural-number computation of size about `k` joins of `≈ k·s·log₂ B`-bit numbers.

Main results (all for arbitrary `k a m`, including `k` that is not a power of two and the
truncated subtraction `e - 2^n` in `grow`):

* `growPack_eq`       : the packed grow recursion equals `pack` of `grow`.
* `leaves_grow`        : `leaves (grow a n e) = 2^(a+n) + e*2^a` whenever `e ≤ 2^n`.
* `height_grow_le`     : `height (grow a n e) ≤ a+n+1`.
* `leaves_tree`        : `0 < k → leaves (tree k a) = k*2^a`.
* `fastCount_eq_count` : `fastCount k a m = count (tree k a) k m`.
* `attempts_ceiling`   : for a positive count `c`, the Octopus attempt count
  `PorsModel.cost` is the ceiling `⌈binom(k*2^a) k / c⌉`.

Uses the unchanged `FloorStudy/Prior.lean` (Hrishikesh Huilgolkar).
-/

namespace FloorStudy.OctopusCounts

open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsOctopus
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsCapacity
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsCdf
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.TermPors
open _root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel

/-- `pack` of `grow a n e`, computed without building the tree. -/
def growPack (B X cut a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => if e = 0 then perfect B X cut a else perfect B X cut (a+1)
  | n+1, e => if e = 0 then perfect B X cut (a+(n+1)) else
    if 2^(n+1) ≤ e then perfect B X cut (a+(n+2)) else
    join B cut (growPack B X cut a n (min e (2^n))) (growPack B X cut a n (e - 2^n))

theorem growPack_eq (B X cut a n e : ℕ) :
    growPack B X cut a n e = pack B X cut (grow a n e) := by
  induction n generalizing e with
  | zero =>
    by_cases h : e = 0
    · simp [growPack, grow, h, pack_full]
    · simp [growPack, grow, h, pack_full]
  | succ n ih =>
    by_cases h : e = 0
    · simp [growPack, grow, h, pack_full]
    · by_cases h2 : 2^(n+1) ≤ e
      · simp [growPack, grow, h, h2, pack_full]
      · simp [growPack, grow, h, h2, pack, ih]

theorem leaves_full (h : ℕ) : leaves (full h) = 2^h := full_leaves h

theorem leaves_grow (a n e : ℕ) (he : e ≤ 2^n) :
    leaves (grow a n e) = 2^(a+n) + e*2^a := by
  induction n generalizing e with
  | zero =>
    by_cases h : e = 0
    · simp [grow, h, leaves_full]
    · have : e = 1 := by simp at he; omega
      subst this
      simp [grow, leaves_full, pow_succ]; ring
  | succ n ih =>
    by_cases h : e = 0
    · simp [grow, h, leaves_full]
    · by_cases h2 : 2^(n+1) ≤ e
      · have : e = 2^(n+1) := le_antisymm he h2
        subst this
        simp only [grow, h, h2, ite_false, ite_true, leaves_full]
        rw [show a+(n+2) = (a+(n+1))+1 by omega, pow_succ, ← pow_add]
        ring_nf
      · simp only [grow, h, h2, ite_false, leaves]
        have hp : 2^(n+1) = 2*2^n := by rw [pow_succ]; ring
        by_cases h3 : e ≤ 2^n
        · rw [min_eq_left h3, ih e h3, Nat.sub_eq_zero_of_le h3, ih 0 (Nat.zero_le _)]
          rw [show a+(n+1) = (a+n)+1 by omega, pow_succ]; ring
        · have h4 : e - 2^n ≤ 2^n := by omega
          rw [min_eq_right (by omega), ih _ le_rfl, ih _ h4]
          have e' : e = 2^n + (e - 2^n) := by omega
          conv_rhs => rw [e']
          rw [show a+(n+1) = (a+n)+1 by omega, pow_succ, pow_add]; ring

theorem height_grow_le (a n e : ℕ) : height (grow a n e) ≤ a+n+1 := by
  induction n generalizing e with
  | zero =>
    by_cases h : e = 0 <;> simp [grow, h, full_height]
  | succ n ih =>
    by_cases h : e = 0
    · simp [grow, h, full_height]
    · by_cases h2 : 2^(n+1) ≤ e
      · simp [grow, h, h2, full_height]; omega
      · simp only [grow, h, h2, ite_false, height]
        have := ih (min e (2^n))
        have := ih (e - 2^n)
        omega

theorem leaves_tree {k : ℕ} (a : ℕ) (hk : 0 < k) : leaves (tree k a) = k*2^a := by
  have lo : 2^k.log2 ≤ k := Nat.log2_self_le (by omega)
  have hi : k < 2^(k.log2+1) := Nat.lt_log2_self
  rw [tree, leaves_grow a k.log2 _ (by rw [pow_succ] at hi; omega), pow_add]
  have : k = 2^k.log2 + (k - 2^k.log2) := by omega
  conv_rhs => rw [this]
  ring

theorem height_tree_le (k a : ℕ) : height (tree k a) ≤ a+k.log2+1 := height_grow_le _ _ _

/-- Radix stride: above `k·height(tree k a)` and above the cutoff `m`. -/
def stride (k a m : ℕ) : ℕ := max (k*(a+k.log2+1)+1) (m+1)

/-- Radix base: above `(2·leaves)^k + 1`. -/
def base (k a : ℕ) : ℕ := (2*(k*2^a))^k + 2

/-- Fast, kernel-evaluable value of `count (tree k a) k m`, with explicit radix data. -/
def fastWith (B s k a m : ℕ) : ℕ :=
  readCount B (B^s) k m (growPack B (B^s) ((B^s)^(k+1)) a k.log2 (k - 2^k.log2))

/-- Fast, kernel-evaluable value of `count (tree k a) k m`. -/
def fastCount (k a m : ℕ) : ℕ := fastWith (base k a) (stride k a m) k a m

/-- The fast evaluator with any admissible radix data equals the model count. -/
theorem fastWith_eq_count {B s k a m : ℕ} (hs : k*(a+k.log2+1) < s) (hm : m < s)
    (hB : (2*(k*2^a))^k + 1 < B) :
    fastWith B s k a m = count (tree k a) k m := by
  unfold fastWith
  rw [growPack_eq]
  apply correct (tree k a) k m s B
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left k (height_tree_le k a)) hs
  · exact hm
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hB ⊢; omega
    · rw [leaves_tree a hk]; omega

theorem fastCount_eq_count (k a m : ℕ) : fastCount k a m = count (tree k a) k m := by
  apply fastWith_eq_count
  · unfold stride; omega
  · unfold stride; omega
  · unfold base; omega

/-- The Octopus attempt count is the ceiling of `binom(k·2^a, k) / count` when the
count is positive: `cost·c` is the least multiple of `c` that is at least `binom`. -/
theorem attempts_ceiling {T : Shape} {k a m : ℕ} (hc : 0 < count T k m) :
    binom (k*2^a) k ≤ cost T k a m * count T k m ∧
      cost T k a m * count T k m < binom (k*2^a) k + count T k m := by
  have e : cost T k a m = (binom (k*2^a) k + count T k m - 1) / count T k m := rfl
  rw [e]
  generalize count T k m = c at *
  generalize binom (k*2^a) k = n
  have h1 : (n + c - 1) / c * c ≤ n + c - 1 := Nat.div_mul_le_self _ _
  have h2 := Nat.lt_div_mul_add (a := n + c - 1) hc
  constructor <;> omega

/-- Kernel-evaluable Octopus attempt count. -/
def fastAttempts (k a m : ℕ) : ℕ :=
  (binom (k*2^a) k + fastCount k a m - 1) / fastCount k a m

theorem cost_eq_fast (k a m : ℕ) : cost (tree k a) k a m = fastAttempts k a m := by
  unfold fastAttempts
  rw [fastCount_eq_count]
  rfl

/-- Positive support transfers along the window: a positive count at a cutoff stays
positive at every later cutoff. -/
theorem support_mono {T : Shape} {k i j : ℕ} (h : i ≤ j) (hi : 0 < count T k i) :
    0 < count T k j := lt_of_lt_of_le hi (counts_mono T k h)

end FloorStudy.OctopusCounts
