import FloorStudy.ForsRows16.Main

/-!
# Kernel-checked shape coverage for the q = 2^16 FORS+C exclusion

Every FORS+C shape `(d,u,k,a)` with `k ≥ 2` that fits the strict byte budget
(`B ≤ 3187` at the shortest admissible length `l = 19`) is rejected by one of

* `fixedBad`  : fixed signing work already exceeds 10,000,000 (with `l*w ≥ 243`);
* `gasBad`    : the strict headline gas fails at `l = 19`, zero deficit;
* `compBad`   : full capacity `2^128 ≤ w^l` exceeds attempts × unrestricted
                compositions, for every length/deficit allowed by bytes and gas;
* `riskBad`   : a kernel-checked risk corner of `FloorStudy.ForsRows16` dominates
                `(h, k-1, a, z)` for every signing-permitted `z`;
* the single terminal shape `(d,u,k,a) = (1,15,9,16)` (handled in `Main`).

The coverage statement `covered = true` is checked by `decide +kernel`.
-/

namespace FloorStudy.ForsExclusion16
open FloorStudy.ForsRows16

/-- Signing cap. -/
def cap : ℕ := 10000000

/-- Byte room: `F + h + d*l ≤ (3155 - 4d)/16`, so `F + d*l ≤ room`. -/
def room (d u : ℕ) : ℕ := (3155 - 4*d)/16 - d*u
/-- Hypertree work at the minimal `l*w = 243`. -/
def cLow (d u : ℕ) : ℕ := d*(2^u*245-1)
/-- FORS leaf work plus one. -/
def cF (k a : ℕ) : ℕ := (k-1)*(3*2^a-1)+1
/-- Bytes at `l = 19`. -/
def b0 (d u k a : ℕ) : ℕ := 32+16*((k-1)*(a+1)+d*u+d*19)+4*d
/-- Raw verifier hashes at zero deficit. -/
def h0 (d u k a : ℕ) : ℕ := 2+d*u+(k-1)*(a+1)+d*2

def fixedBad (d u k a : ℕ) : Bool := decide (cap < cLow d u + d + cF k a + 2*2^a)
def gasBad (d u k a : ℕ) : Bool :=
  decide (127520000 < 16000*b0 d u k a + 194204*h0 d u k a + 36118080)
/-- Largest deficit permitted by strict gas at the smallest byte count. -/
def vMax (d u k a : ℕ) : ℕ :=
  (127520000 - 36118080 - 16000*b0 d u k a - 194204*h0 d u k a) / (194204*d)
/-- Largest length permitted by the byte budget. -/
def lMax (d u k a : ℕ) : ℕ := (room d u - (k-1)*(a+1))/d
/-- Largest number of WOTS attempts the signing budget can pay for. -/
def aMax (d u k a : ℕ) : ℕ := (cap - cLow d u - cF k a - 2*2^a)/d
/-- Kernel-friendly binomial coefficient. -/
def chooseK (n r : ℕ) : ℕ := n.descFactorial r / r.factorial

theorem chooseK_eq (n r : ℕ) : chooseK n r = n.choose r :=
  (Nat.choose_eq_descFactorial_div_factorial n r).symm

def compBad (d u k a : ℕ) : Bool :=
  decide (aMax d u k a *
    chooseK (vMax d u k a + (lMax d u k a - 1)) (lMax d u k a - 1) < 2^128)

def cornerHit (d u k a : ℕ) (c : Corner) : Bool :=
  decide (d*u ≤ c.h) && decide (k-1 ≤ c.m) && decide (a ≤ c.a) &&
    (decide (22 ≤ c.z) || decide (cap < cLow d u + d + cF k a + 2*2^(c.z+1)))

def riskBad (d u k a : ℕ) : Bool := corners.any (cornerHit d u k a)

def isTerminal (d u k a : ℕ) : Bool := d == 1 && u == 15 && k == 9 && a == 16

def reject (d u k a : ℕ) : Bool :=
  fixedBad d u k a || gasBad d u k a || compBad d u k a || riskBad d u k a ||
    isTerminal d u k a

/-- Bounded universal quantifier, evaluated by the kernel. -/
def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && allBelow n f

theorem allBelow_spec {n : ℕ} {f : ℕ → Bool} (h : allBelow n f = true) :
    ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h.2 i hi
    · exact h.1

/-- Spare room for `F = (k-1)(a+1)` after the minimal `d*19` WOTS chains. -/
def spare (d u : ℕ) : ℕ := room d u - 19*d

def shapeOK (d u : ℕ) : Bool :=
  allBelow (spare d u + 2) fun k => decide (k < 2) ||
    allBelow (min 23 (spare d u / (k-1))) fun a => decide (a = 0) || reject d u k a

def pairOK (d u : ℕ) : Bool := decide (room d u < 19*d) || shapeOK d u

def covered : Bool :=
  allBelow 10 fun d => decide (d = 0) || allBelow 73 fun u => decide (u = 0) || pairOK d u

set_option maxRecDepth 100000 in
theorem covered_true : covered = true := by decide +kernel

end FloorStudy.ForsExclusion16
