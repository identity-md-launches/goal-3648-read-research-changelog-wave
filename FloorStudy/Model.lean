import FloorStudy.Prior
import FloorStudy.Gas

/-!
# Shared feasible-set model for the floor certificates

This file builds `FloorStudy.Feasible p B H signing` on top of the credited prior proof in
`FloorStudy/Prior.lean` (Hrishikesh Huilgolkar, `Global.lean`, SHA-256
029f285a94d25602a04e10039d40add292cfb5b36197faa4cf70bcd06a27a9b1, see `FloorStudy/SOURCES.md`).

* `p` is log₂ of the signing-query budget: `p = 16` (q_s = 65536) or `p = 20` (q_s = 1048576).
* `B` is the signature size in bytes (16-byte digests).
* `H` is the *raw* verifier hash count (number of hash calls the verifier makes), not the
  calibrated Sage operation count `ops` of `estimate_contract_verify_gas`; see `forsOps`,
  `porsOps` below for the calibrated count and how it differs.
* `signing` is the expected signing hash count.

Every admissible tuple determines `B`, `H` and `signing` by the very same functions that the
prior theorem uses (`PorsRadix.bytes/verifier/signer` with the exact Octopus chooser
`PorsModel.choice` for PORS+FP, and `ForsRisk.forsBytes/forsVerify/forsSign` for FORS+C).
All parameters are explicit existentials.

Modeling hypotheses (inherited from the prior proof, named here so they are visible):
* (M1) h = d·u with integer d, u ≥ 1 (every divisor d of h, including d = 1).
* (M2) full-word WOTS+C: integer radix w ≥ 2, length l ≥ 1, capacity w^l ≥ 2^128, attainable
  digit sum s (at least one word in `layer w l s`), uniform independent digit grinding.
* (M3) PORS+FP security: the study's clipped occupancy predicate `PorsOrder.expectation ≤ 2^-128`.
* (M4) FORS+C security: effective (k−1)-tree risk with forced-zero grinding z ≥ a,
  `risk · 2^128 ≤ 2^z`; z = a is the study's fixed-grinding implementation.
* (M5) PORS+FP Octopus authentication-set size m is the *exact* gas-ratio chooser
  `PorsModel.choice` (first accepting cutoff, else the twentieth).
* (M6) Caps: signing ≤ 10 000 000 expected hashes, raw verifier hashes H ≤ 450.
The theorem characterises the study's predicate, not a full security reduction.
-/

namespace FloorStudy

/-! ## PORS+FP components (from the prior proof) -/

/-- Octopus-shaped left-filled PORS tree used by the exact chooser. -/
def porsTree (k a : ℕ) :=
  _root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel.tree k a

/-- PORS+FP signature bytes. -/
def porsBytes (d u k m l : ℕ) : ℕ :=
  _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix.bytes d u k m l

/-- PORS+FP raw verifier hash count. -/
def porsVerifier (d u k m w l s : ℕ) : ℕ :=
  _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix.verifier d u k m w l s

/-- PORS+FP expected signing hash count (with the exact Octopus grinding cost). -/
def porsSigning (d u k a w l s m : ℕ) : ℕ :=
  _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix.signer d u k a w l s
    (_root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel.cost (porsTree k a) k a m)

/-- Admissibility of a PORS+FP tuple (d, u, k, a, w, l, s, m) at q_s = 2^p. -/
def PorsAdmissible (p d u k a w l s m : ℕ) : Prop :=
  0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ 2≤w ∧ 0<l ∧ 2^128≤w^l ∧
  0<Fintype.card (_root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix.layer w l s) ∧
  _root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel.choice (porsTree k a) d u k a w l s m ∧
  porsSigning d u k a w l s m ≤ 10000000 ∧
  porsVerifier d u k m w l s ≤ 450 ∧
  _root_.B_00db9c0a8c30a3881a08a867fa6978973730dc80552d7783efcd4d1c97ce0dfa.PorsOrder.expectation p (d*u) k a ≤ 1/(2:ℚ)^128

/-! ## FORS+C components (from the prior proof) -/

/-- FORS+C signature bytes. -/
def forsBytes (d u k a l : ℕ) : ℕ :=
  _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.forsBytes d u k a l

/-- FORS+C raw verifier hash count. -/
def forsVerifier (d u k a w l s : ℕ) : ℕ :=
  _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.forsVerify d u k a w l s

/-- FORS+C expected signing hash count with z forced-zero bits. -/
def forsSigning (d u k a z w l s : ℕ) : ℕ :=
  _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.forsSign d u k a z w l s

/-- Admissibility of a FORS+C tuple (d, u, k, a, z, w, l, s) at q_s = 2^p. -/
def ForsAdmissible (p d u k a z w l s : ℕ) : Prop :=
  0<d ∧ 0<u ∧ 0<k ∧ 0<a ∧ a≤z ∧ 2≤w ∧ 0<l ∧ 2^128≤w^l ∧
  0<Fintype.card (_root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.PorsRadix.layer w l s) ∧
  forsSigning d u k a z w l s ≤ 10000000 ∧
  forsVerifier d u k a w l s ≤ 450 ∧
  _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.risk (2^p) (d*u) k a*2^128 ≤ (2:ℚ)^z

/-! ## The feasible set -/

/-- `Feasible p B H signing`: some admissible PORS+FP or FORS+C tuple at q_s = 2^p has
    signature bytes `B`, raw verifier hashes `H` and expected signing hashes `signing`,
    all computed from the tuple. -/
def Feasible (p B H signing : ℕ) : Prop :=
  (∃ d u k a w l s m : ℕ, PorsAdmissible p d u k a w l s m ∧
      B = porsBytes d u k m l ∧ H = porsVerifier d u k m w l s ∧
      signing = porsSigning d u k a w l s m) ∨
  (∃ d u k a z w l s : ℕ, ForsAdmissible p d u k a z w l s ∧
      B = forsBytes d u k a l ∧ H = forsVerifier d u k a w l s ∧
      signing = forsSigning d u k a z w l s)

theorem pors_feasible {p d u k a w l s m : ℕ} (adm : PorsAdmissible p d u k a w l s m) :
    Feasible p (porsBytes d u k m l) (porsVerifier d u k m w l s) (porsSigning d u k a w l s m) :=
  Or.inl ⟨d,u,k,a,w,l,s,m,adm,rfl,rfl,rfl⟩

theorem fors_feasible {p d u k a z w l s : ℕ} (adm : ForsAdmissible p d u k a z w l s) :
    Feasible p (forsBytes d u k a l) (forsVerifier d u k a w l s) (forsSigning d u k a z w l s) :=
  Or.inr ⟨d,u,k,a,z,w,l,s,adm,rfl,rfl,rfl⟩

/-- Every feasible point lies in the benchmark box. -/
theorem feasible_box {p B H signing : ℕ} (h : Feasible p B H signing) :
    H ≤ 450 ∧ signing ≤ 10000000 := by
  rcases h with ⟨d,u,k,a,w,l,s,m,⟨-,-,-,-,-,-,-,-,-,sg,ve,-⟩,-,rfl,rfl⟩ |
      ⟨d,u,k,a,z,w,l,s,⟨-,-,-,-,-,-,-,-,-,sg,ve,-⟩,-,rfl,rfl⟩
  · exact ⟨ve,sg⟩
  · exact ⟨ve,sg⟩

/-- Byte projection: the bytes of the feasible set are exactly the prior union
    `SignatureSize.pors ∨ SignatureSize.fors`. -/
theorem byte_projection (p B : ℕ) :
    (∃ H s, Feasible p B H s) ↔ (SignatureSize.pors p B ∨ SignatureSize.fors p B) := by
  constructor
  · rintro ⟨H,sg',⟨d,u,k,a,w,l,s,m,⟨hd,hu,hk,ha,hw,hl,cap,live,ch,sg,ve,risk⟩,hB,-,-⟩ |
        ⟨d,u,k,a,z,w,l,s,⟨hd,hu,hk,ha,hz,hw,hl,cap,live,sg,ve,risk⟩,hB,-,-⟩⟩
    · exact Or.inl ⟨d,u,k,a,w,l,s,m,hd,hu,hk,ha,hw,hl,cap,live,ch,sg,ve,risk,hB.symm⟩
    · exact Or.inr ⟨d,u,k,a,z,w,l,s,hd,hu,hk,ha,hz,hw,hl,cap,live,sg,ve,risk,hB.symm⟩
  · rintro (⟨d,u,k,a,w,l,s,m,hd,hu,hk,ha,hw,hl,cap,live,ch,sg,ve,risk,hB⟩ |
        ⟨d,u,k,a,z,w,l,s,hd,hu,hk,ha,hz,hw,hl,cap,live,sg,ve,risk,hB⟩)
    · exact ⟨_,_,Or.inl ⟨d,u,k,a,w,l,s,m,⟨hd,hu,hk,ha,hw,hl,cap,live,ch,sg,ve,risk⟩,hB.symm,rfl,rfl⟩⟩
    · exact ⟨_,_,Or.inr ⟨d,u,k,a,z,w,l,s,⟨hd,hu,hk,ha,hz,hw,hl,cap,live,sg,ve,risk⟩,hB.symm,rfl,rfl⟩⟩

theorem byte_set_eq (p : ℕ) :
    {B : ℕ | ∃ H s, Feasible p B H s} = {b : ℕ | SignatureSize.pors p b ∨ SignatureSize.fors p b} :=
  Set.ext fun B ↦ byte_projection p B

/-- `SignatureSize.full_word_minima` transferred to the projection of `Feasible`. -/
theorem byte_minima (p : ℕ) (regime : p=16 ∨ p=20) :
    IsLeast {B : ℕ | ∃ H s, Feasible p B H s} (if p=16 then 2792 else 3000) := by
  rw [byte_set_eq]
  exact SignatureSize.full_word_minima p regime

theorem byte_minima_16 : IsLeast {B : ℕ | ∃ H s, Feasible 16 B H s} 2792 :=
  byte_minima 16 (Or.inl rfl)

theorem byte_minima_20 : IsLeast {B : ℕ | ∃ H s, Feasible 20 B H s} 3000 :=
  byte_minima 20 (Or.inr rfl)

/-- No feasible point at q_s = 2^16 has fewer than 2,792 bytes; one with exactly 2,792 exists. -/
theorem byte_floor_16 :
    (∃ H s, Feasible 16 2792 H s) ∧ ∀ B H s, Feasible 16 B H s → 2792 ≤ B :=
  ⟨byte_minima_16.1, fun _ H s h ↦ byte_minima_16.2 ⟨H,s,h⟩⟩

theorem byte_floor_20 :
    (∃ H s, Feasible 20 3000 H s) ∧ ∀ B H s, Feasible 20 B H s → 3000 ≤ B :=
  ⟨byte_minima_20.1, fun _ H s h ↦ byte_minima_20.2 ⟨H,s,h⟩⟩

/-! ## Track gas metric

The headline formula and its exact rational interpretation are defined in `FloorStudy.Gas`.
The Model entry points below share that implementation. -/

/-- Round n/1000 to the nearest integer, ties to even. -/
def roundHalfEvenMilli (n : ℕ) : ℕ := roundHalfEvenDiv n 1000

/-- The track metric at signature bytes `B` and raw verifier hash count `X`. -/
def trackGas (B X : ℕ) : ℕ := headlineGas B X

theorem trackGas_eq_headlineGas (B H : ℕ) : trackGas B H = headlineGas B H := rfl

/-- `trackGas` unfolds to the single canonical execution term `execGas = roundHalfEvenDiv · 1000`
    of `FloorStudy.Gas`, applied to the raw numerator `execNum H = 36117580 + 194204·H`. -/
theorem trackGas_exec (B H : ℕ) :
    trackGas B H = max (16 * B + roundHalfEvenMilli (execNum H)) (40 * B) := rfl

/-- `roundHalfEvenMilli n` is the rational `n / 1000` rounded to nearest, ties to even. -/
theorem roundHalfEvenMilli_eq_ratRound (n : ℕ) :
    ((roundHalfEvenMilli n : ℕ) : ℤ) = ratRoundHalfEven ((n : ℚ) / 1000) :=
  roundHalfEvenDiv_eq_ratRound n 1000 (by norm_num)

/-- **Exact nearest-even behaviour of the Model metric**: `trackGas B H` is
    `max(16 B + round_even(36117.58 + 194.204 H), 40 B)` with the exact rational term. -/
theorem trackGas_eq_rat (B H : ℕ) :
    ((trackGas B H : ℕ) : ℤ) =
      max (16 * (B : ℤ) + ratRoundHalfEven (36117.58 + 194.204 * (H : ℚ))) (40 * (B : ℤ)) :=
  headlineGas_eq_rat B H

/-- At `H = 230` the exact term is the tie `80784.5`; nearest-even gives `80784`. -/
theorem trackGas_230 (B : ℕ) : trackGas B 230 = max (16 * B + 80784) (40 * B) := by
  rw [trackGas_eq_headlineGas, headlineGas, execGas_230]

/-- The rounding is within half a unit of the exact rational value. -/
theorem roundHalfEvenMilli_close (n : ℕ) :
    |((roundHalfEvenMilli n : ℕ) : ℚ) - (n : ℚ)/1000| ≤ 1/2 := by
  have hd := Nat.div_add_mod n 1000
  have hr := Nat.mod_lt n (show 0 < 1000 by norm_num)
  have key : (n : ℚ)/1000 = ((n/1000 : ℕ) : ℚ) + ((n%1000 : ℕ) : ℚ)/1000 := by
    have : (n : ℚ) = 1000*((n/1000 : ℕ) : ℚ) + ((n%1000 : ℕ) : ℚ) := by exact_mod_cast hd.symm
    rw [this]; ring
  rw [key]
  have r0 : (0:ℚ) ≤ ((n%1000 : ℕ) : ℚ) := by positivity
  have r1 : ((n%1000 : ℕ) : ℚ) < 1000 := by exact_mod_cast hr
  unfold roundHalfEvenMilli roundHalfEvenDiv
  split_ifs with h1 h2 h3
  · have : ((n%1000 : ℕ) : ℚ) < 500 := by exact_mod_cast (show n%1000 < 500 by omega)
    rw [abs_le]; constructor <;> linarith
  · have : (500:ℚ) < ((n%1000 : ℕ) : ℚ) := by exact_mod_cast (show 500 < n%1000 by omega)
    push_cast; rw [abs_le]; constructor <;> linarith
  · have : ((n%1000 : ℕ) : ℚ) = 500 := by exact_mod_cast (by omega : n%1000 = 500)
    rw [this, abs_le]; constructor <;> norm_num
  · have : ((n%1000 : ℕ) : ℚ) = 500 := by exact_mod_cast (by omega : n%1000 = 500)
    push_cast; rw [this, abs_le]; constructor <;> norm_num

/-! ### Calibrated Sage operation count vs raw H

`estimate_contract_verify_gas` (costs.sage:702-734) applies the metric to a calibrated
operation count `ops`, not to the raw hash count `H` of `compute_verification_time`
(costs.sage:641-700). These are the two calibrated counts, for the record. -/

/-- costs.sage:720,726-727: W+C_F+C ops = (k−1)(a+1)+3 + d·((w−1)l − S + 2 + h/d). -/
def forsOps (d u k a w l s : ℕ) : ℕ := (k-1)*(a+1) + 3 + d*(((w-1)*l - s + 2) + u)

/-- costs.sage:720,728-730: W+C_P+FP ops = 2m + k + 5·⌈log₂(k·2^a)⌉ + 27 + d·((w−1)l − S + 2 + h/d). -/
def porsOps (d u k a m w l s : ℕ) : ℕ :=
  2*m + k + 5*Nat.clog 2 (k*2^a) + 27 + d*(((w-1)*l - s + 2) + u)

/-- For FORS+C the calibrated count is exactly the raw count plus one. -/
theorem forsOps_eq (d u k a w l s : ℕ) :
    forsOps d u k a w l s = forsVerifier d u k a w l s + 1 := by
  unfold forsOps forsVerifier
  unfold _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.forsVerify
  unfold _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.leafWords
  ring_nf

/-- For PORS+FP the calibrated count exceeds the raw count by m + 5⌈log₂(k·2^a)⌉ + 26. -/
theorem porsOps_eq (d u k a m w l s : ℕ) :
    porsOps d u k a m w l s = porsVerifier d u k m w l s + m + 5*Nat.clog 2 (k*2^a) + 26 := by
  unfold porsOps porsVerifier
  unfold _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix.verifier
  ring_nf

/-- Calibration check: pr-132's 3,204 B / 148,750 gas is G at 316 calibrated ops. -/
theorem trackGas_pr132 : trackGas 3204 316 = 148750 := by decide

/-- Gas of the two byte-floor witnesses with the metric applied to raw H
    (449 and 450 raw verifier hashes, see the prior README). -/
theorem trackGas_floor_raw : trackGas 2792 449 = 167987 ∧ trackGas 3000 450 = 171509 := by decide

end FloorStudy
