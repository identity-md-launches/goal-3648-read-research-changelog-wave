import FloorStudy.ForsExclusion16.Check
import FloorStudy.ForsBounds.Main

/-!
# FORS+C strict gas exclusion at q_s = 2^16

`fors_gas_floor_16`: every FORS+C tuple admissible in the shared model
(`FloorStudy.ForsAdmissible 16`, all `d,u ≥ 1`, `k ≥ 1`, `z ≥ a`, all integer radices
and full-capacity lengths, every attainable digit sum) has headline gas
`FloorStudy.trackGas B H ≥ 127520`, with raw verifier hashes `H` and exact
nearest-even rounding.

Proof: assume `trackGas < 127520`. `FloorStudy.ForsBounds` gives `l ≥ 19`, `l*w ≥ 243`,
`z ≤ 22`, `d*u ≤ 72`. `k = 1` is rejected by the exact k=1 risk. For `k ≥ 2` the shape
lies in the kernel-checked loop of `Check.covered_true`, and each rejection reason
(`fixedBad`, `gasBad`, `compBad`, `riskBad` via the 220 kernel-checked corners of
`FloorStudy.ForsRows16`, and the terminal shape `(1,15,9,16)` via its least secure `z = 17`
and the signing budget over all 27 lengths `19..45`) is proved sound below.
This characterizes the study's predicate, not a full security reduction.
-/

namespace FloorStudy.ForsExclusion16
open FloorStudy.ForsRows16 FloorStudy.ForsRiskBounds
open _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e

/-- Unrestricted composition counts are monotone in the deficit and the length. -/
theorem choose_mono {e v l L : ℕ} (he : e ≤ v) (hl : l ≤ L) :
    (e + l).choose l ≤ (v + L).choose L := by
  calc (e + l).choose l ≤ (v + l).choose l := Nat.choose_le_choose l (by omega)
    _ = (v + l).choose v := (@Nat.choose_symm_add v l).symm
    _ ≤ (v + L).choose v := Nat.choose_le_choose v (by omega)
    _ = (v + L).choose L := @Nat.choose_symm_add v L

/-- Full capacity at a length at most 45 forces `l*w ≥ 248`. -/
theorem lw_ge_248 {w l : ℕ} (hl : 19 ≤ l) (hL : l ≤ 45)
    (cap : 2^128 ≤ w^l) : 248 ≤ l*w := by
  by_contra hn
  have hw : w ≤ 247 / l := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    rw [Nat.mul_comm]; omega)
  have hsmall : (247 / l)^l < 2^128 := by
    interval_cases l <;> norm_num
  exact absurd (cap.trans (Nat.pow_le_pow_left hw l)) (not_le.mpr hsmall)

/-- Pure arithmetic facts extracted from an admissible strict-gas candidate with `k ≥ 2`. -/
structure Facts (d u k a z w l s : ℕ) : Prop where
  hd : 0 < d
  hu : 0 < u
  hk : 2 ≤ k
  ha : 0 < a
  haz : a ≤ z
  hz : z ≤ 22
  hl : 19 ≤ l
  hlw : 243 ≤ l*w
  hdu : d*u ≤ 72
  bytes : 32+16*((k-1)*(a+1)+d*u+d*l)+4*d ≤ 3187
  gas : 16000*(32+16*((k-1)*(a+1)+d*u+d*l)+4*d) +
      194204*(2+d*u+(k-1)*(a+1)+d*(ForsBounds.deficit w l s+2)) + 36118080 ≤ 127520000
  sign : d*(2^u*(l*w+2)-1 + PorsRadix.attempts w l s) + ((k-1)*(3*2^a-1)+1) + 2*2^z ≤ cap
  attPos : 1 ≤ PorsRadix.attempts w l s
  comp : 2^128 ≤ PorsRadix.attempts w l s *
      (ForsBounds.deficit w l s + (l-1)).choose (l-1)
  cap128 : 2^128 ≤ w^l
  risk : Secure 16 (d*u) k a z

theorem facts_of {d u k a z w l s : ℕ}
    (adm : FloorStudy.ForsAdmissible 16 d u k a z w l s)
    (hg : ForsBounds.StrictGas 16 (FloorStudy.forsBytes d u k a l)
      (FloorStudy.forsVerifier d u k a w l s)) (hk : 2 ≤ k) :
    Facts d u k a z w l s := by
  obtain ⟨_, hz, _, hl, hlw, hdu⟩ := ForsBounds.strict16_envelope adm hg
  have hsec := admissible_secure adm
  rcases adm with ⟨hd,hu,_,hapos,haz,hw,hl',cap',live,sign,ver,risk⟩
  have hatt := ForsBounds.capacity_le_attempts_mul_card live
  have hlay := ForsBounds.layer_le_compositions (w:=w) (s:=s) hl'
  have hcomp : w^l ≤ PorsRadix.attempts w l s *
      (ForsBounds.deficit w l s + (l-1)).choose (l-1) :=
    hatt.trans (Nat.mul_le_mul_left _ hlay)
  have attPos : 1 ≤ PorsRadix.attempts w l s := by
    rcases Nat.eq_zero_or_pos (PorsRadix.attempts w l s) with h0 | h0
    · rw [h0, zero_mul] at hatt
      have : 1 ≤ 2^128 := Nat.one_le_two_pow
      omega
    · exact h0
  change FloorStudy.trackGas _ _ < 127520 at hg
  rw [FloorStudy.trackGas_eq_headlineGas, FloorStudy.headlineGas_lt_iff_bounds] at hg
  unfold FloorStudy.execNum at hg
  unfold FloorStudy.forsBytes FloorStudy.forsVerifier ForsRisk.forsBytes ForsRisk.forsVerify
    ForsRisk.leafWords at hg
  unfold FloorStudy.forsSigning ForsRisk.forsSign at sign
  have hdef : (w-1)*l - s = ForsBounds.deficit w l s := rfl
  rw [hdef] at hg
  refine ⟨hd, hu, hk, hapos, haz, hz, hl, hlw, hdu, ?_, ?_, ?_, attPos,
    cap'.trans hcomp, cap', hsec⟩
  · clear * - hg
    generalize ForsBounds.deficit w l s = e at hg ⊢
    generalize (k-1)*(a+1) = F at hg ⊢
    generalize d*u = DU at hg ⊢
    generalize d*l = DL at hg ⊢
    generalize d*(e+2) = DE at hg ⊢
    omega
  · clear * - hg
    generalize ForsBounds.deficit w l s = e at hg ⊢
    generalize (k-1)*(a+1) = F at hg ⊢
    generalize d*u = DU at hg ⊢
    generalize d*l = DL at hg ⊢
    generalize d*(e+2) = DE at hg ⊢
    generalize 32 + 16 * (F + DU + DL) + 4 * d = B at hg ⊢
    generalize 2 + DU + F + DE = X at hg ⊢
    obtain ⟨h1, h2⟩ := hg
    have h3 : 16 * B ≤ 127520 := by omega
    have h4 : 1000 * (127520 - 16 * B) = 127520000 - 16000 * B := by omega
    rw [h4] at h2
    rcases h2 with h | ⟨h, -⟩ <;> omega
  · clear * - sign; unfold cap; omega

section Reasons
variable {d u k a z w l s : ℕ}

private theorem sign_low (f : Facts d u k a z w l s) :
    cLow d u + d + cF k a + 2*2^a ≤ cap := by
  have h1 : d*(2^u*245-1) ≤ d*(2^u*(l*w+2)-1) := Nat.mul_le_mul_left d (by
    have := Nat.mul_le_mul_left (2^u) (show 245 ≤ l*w+2 by have := f.hlw; omega)
    omega)
  have h2 : d*1 ≤ d*PorsRadix.attempts w l s := Nat.mul_le_mul_left d f.attPos
  have h3 : 2^a ≤ 2^z := Nat.pow_le_pow_right (by decide) f.haz
  have hs := f.sign
  rw [Nat.mul_add] at hs
  unfold cLow cF
  omega

theorem not_fixedBad (f : Facts d u k a z w l s) : fixedBad d u k a = false := by
  have := sign_low f
  unfold fixedBad
  simp only [decide_eq_false_iff_not, not_lt]
  exact this

private theorem room_ge (f : Facts d u k a z w l s) :
    (k-1)*(a+1) + d*l ≤ room d u := by
  have hb := f.bytes
  have : (k-1)*(a+1)+d*u+d*l ≤ (3155 - 4*d)/16 :=
    (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  unfold room; omega

private theorem gas_le (f : Facts d u k a z w l s) :
    16000*b0 d u k a + 194204*(h0 d u k a + d*ForsBounds.deficit w l s) + 36118080
      ≤ 127520000 := by
  have hg := f.gas
  have h19 : d*19 ≤ d*l := Nat.mul_le_mul_left d f.hl
  have he : d*(ForsBounds.deficit w l s+2) = d*ForsBounds.deficit w l s + d*2 := by ring
  rw [he] at hg
  unfold b0 h0
  omega

theorem not_gasBad (f : Facts d u k a z w l s) : gasBad d u k a = false := by
  have := gas_le f
  unfold gasBad
  simp only [decide_eq_false_iff_not, not_lt]
  omega

theorem not_compBad (f : Facts d u k a z w l s) : compBad d u k a = false := by
  unfold compBad
  simp only [decide_eq_false_iff_not, not_lt, chooseK_eq]
  have hd := f.hd
  -- attempts bound
  have hatt : PorsRadix.attempts w l s ≤ aMax d u k a := by
    unfold aMax
    apply (Nat.le_div_iff_mul_le hd).mpr
    have h1 : d*(2^u*245-1) ≤ d*(2^u*(l*w+2)-1) := Nat.mul_le_mul_left d (by
      have := Nat.mul_le_mul_left (2^u) (show 245 ≤ l*w+2 by have := f.hlw; omega)
      omega)
    have h3 : 2^a ≤ 2^z := Nat.pow_le_pow_right (by decide) f.haz
    have hs := f.sign
    rw [Nat.mul_add] at hs
    have hc : PorsRadix.attempts w l s * d = d * PorsRadix.attempts w l s := Nat.mul_comm _ _
    unfold cLow cF
    omega
  -- deficit bound
  have hdef : ForsBounds.deficit w l s ≤ vMax d u k a := by
    unfold vMax
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have := gas_le f
    have hc : ForsBounds.deficit w l s * (194204*d) = 194204*(d*ForsBounds.deficit w l s) := by
      ring
    omega
  -- length bound
  have hlen : l ≤ lMax d u k a := by
    unfold lMax
    apply (Nat.le_div_iff_mul_le hd).mpr
    have := room_ge f
    have hc : l*d = d*l := Nat.mul_comm _ _
    omega
  have hch := choose_mono hdef (show l-1 ≤ lMax d u k a - 1 by omega)
  exact f.comp.trans (Nat.mul_le_mul hatt hch)

theorem not_riskBad (f : Facts d u k a z w l s) : riskBad d u k a = false := by
  unfold riskBad
  rw [Bool.eq_false_iff]
  intro hany
  obtain ⟨c, hc, hhit⟩ := List.any_eq_true.mp hany
  simp only [cornerHit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hhit
  obtain ⟨⟨⟨hh, hm⟩, ha⟩, hz⟩ := hhit
  have hzc : z ≤ c.z := by
    rcases hz with hz | hz
    · exact f.hz.trans hz
    · by_contra hn
      have hp : 2^(c.z+1) ≤ 2^z := Nat.pow_le_pow_right (by decide) (by omega)
      have := sign_low f
      have h1 : d*(2^u*245-1) ≤ d*(2^u*(l*w+2)-1) := Nat.mul_le_mul_left d (by
        have := Nat.mul_le_mul_left (2^u) (show 245 ≤ l*w+2 by have := f.hlw; omega)
        omega)
      have h2 : d*1 ≤ d*PorsRadix.attempts w l s := Nat.mul_le_mul_left d f.attPos
      have hs := f.sign
      rw [Nat.mul_add] at hs
      unfold cLow cF at hz
      omega
  exact corner_certificate (corner_valid_of_mem hc) (by have := f.hk; omega) hh hm ha hzc f.risk

theorem not_terminal (f : Facts d u k a z w l s) : isTerminal d u k a = false := by
  unfold isTerminal
  rw [Bool.eq_false_iff]
  intro ht
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := ht
  have hr : Secure 16 15 9 16 z := by simpa using f.risk
  have hz17 : 17 ≤ z := (terminal_least_z z (by have := f.haz; omega)).mp hr
  have hb := f.bytes
  have hl45 : l ≤ 45 := by omega
  have hlw := lw_ge_248 f.hl hl45 f.cap128
  have hp : 2^17 ≤ 2^z := Nat.pow_le_pow_right (by decide) hz17
  have hs := f.sign
  have h1 : 2^15*248 ≤ 2^15*(l*w+2) := Nat.mul_le_mul_left _ (by omega)
  have h2 := f.attPos
  unfold cap at hs
  norm_num at hs h1 hp
  omega

theorem not_reject (f : Facts d u k a z w l s) : reject d u k a = false := by
  unfold reject
  rw [not_fixedBad f, not_gasBad f, not_compBad f, not_riskBad f, not_terminal f]
  rfl

/-- Every strict candidate with `k ≥ 2` sits inside the kernel-checked loop. -/
theorem reject_of_facts (f : Facts d u k a z w l s) : reject d u k a = true := by
  have hd := f.hd
  have hu := f.hu
  have hk := f.hk
  have hroom := room_ge f
  have h19 : d*19 ≤ d*l := Nat.mul_le_mul_left d f.hl
  have hdu1 : d ≤ d*u := Nat.le_mul_of_pos_right d hu
  have hu1 : u ≤ d*u := Nat.le_mul_of_pos_left u hd
  have hb := f.bytes
  have hd10 : d < 10 := by omega
  have hu73 : u < 73 := by have := f.hdu; omega
  have hcov := allBelow_spec covered_true d hd10
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with h | hcov
  · omega
  have hcov := allBelow_spec hcov u hu73
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with h | hcov
  · omega
  unfold pairOK at hcov
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with h | hcov
  · omega
  have hF : k-1 ≤ (k-1)*(a+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hsp : (k-1)*(a+1) ≤ spare d u := by unfold spare; omega
  have hcov := allBelow_spec hcov k (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with h | hcov
  · omega
  have ha1 : a + 1 ≤ spare d u / (k-1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hsp)
  have hcov := allBelow_spec hcov a (by have := f.hz; have := f.haz; omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hcov
  rcases hcov with h | hcov
  · have := f.ha; omega
  exact hcov

end Reasons

/-- **FORS+C strict exclusion at q_s = 2^16.** No admissible FORS+C tuple beats 127,520 gas. -/
theorem fors_gas_floor_16 : ∀ d u k a z w l s,
    FloorStudy.ForsAdmissible 16 d u k a z w l s →
      127520 ≤ FloorStudy.trackGas (FloorStudy.forsBytes d u k a l)
        (FloorStudy.forsVerifier d u k a w l s) := by
  intro d u k a z w l s adm
  by_contra hn
  have hg : ForsBounds.StrictGas 16 (FloorStudy.forsBytes d u k a l)
      (FloorStudy.forsVerifier d u k a w l s) := by
    change FloorStudy.trackGas _ _ < 127520
    omega
  have hz := ForsBounds.z_le_22 adm
  have hk0 : 0 < k := adm.2.2.1
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have hk1 : k = 1 := by omega
    subst hk1
    exact FloorStudy.ForsRows16.k1_reject (h:=d*u) (a:=a) (show z < 128 by omega)
      (admissible_secure adm)
  · have f := facts_of adm hg hk
    have h1 := reject_of_facts f
    rw [not_reject f] at h1
    exact Bool.false_ne_true h1

end FloorStudy.ForsExclusion16
