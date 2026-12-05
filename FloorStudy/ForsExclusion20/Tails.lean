import FloorStudy.ForsExclusion20.LengthData
import FloorStudy.ForsExclusion20.Coverage

namespace FloorStudy.ForsExclusion20

open ForsBounds ForsRows20 ForsRiskBounds
open _root_.B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e

def TailValid (t : Terminal) (r : LengthRow) : Prop :=
  0 < r.radix ∧
  (r.radix-1)^r.length < 2^128 ∧
  deficitLimit t.d t.u t.k t.a r.length ≤ r.deficit ∧
  (if r.signing then
    budget t.d t.u t.k t.a t.z (r.length*r.radix) < 1
   else
    budget t.d t.u t.k t.a t.z (r.length*r.radix) *
      compositions r.deficit (r.length-1) < r.radix^r.length)

instance (t : Terminal) (r : LengthRow) : Decidable (TailValid t r) := by
  unfold TailValid
  infer_instance

def terminalCovered (i : Fin 25) : Bool :=
  let t := terminal i
  let rows := lengthRows i
  (rows.map LengthRow.length == List.range' 19 (maxLength t.d t.u t.k t.a + 1 - 19)) &&
    rows.all fun r => decide (TailValid t r)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem terminals_covered : (List.finRange 25).all terminalCovered = true := by
  decide +kernel

theorem tail_reject {t : Terminal} {r : LengthRow} {z w l s : ℕ}
    (hl : l = r.length) (hz : t.z ≤ z) (hr : TailValid t r)
    (ha : ForsAdmissible 20 t.d t.u t.k t.a z w l s)
    (hg : StrictGas 20 (forsBytes t.d t.u t.k t.a l)
      (forsVerifier t.d t.u t.k t.a w l s)) : False := by
  subst l
  obtain ⟨hd, _, _, _, _, _, hlpos, cap, live, sign, ver, _⟩ := ha
  obtain ⟨hrpos, hrpred, hrdef, htail⟩ := hr
  have hw : r.radix ≤ w := by
    by_contra hn
    have hwp : w ≤ r.radix - 1 := by omega
    exact (not_lt_of_ge cap) ((Nat.pow_le_pow_left hwp _).trans_lt hrpred)
  have hs := (attempts_budget hd hz (Nat.mul_le_mul_left r.length hw) sign).1
  have he := (deficit_bound hd le_rfl hg ver).trans hrdef
  split at htail
  · exact (not_lt_of_ge ((attempts_pos cap live).trans hs)) htail
  · rw [compositions_eq] at htail
    have hc := radix_composition hlpos live hs he le_rfl
    exact (not_lt_of_ge (Nat.pow_le_pow_left hw _)) (hc.trans_lt htail)

theorem terminal_reject (i : Fin 25) {z w l s : ℕ}
    (ha : ForsAdmissible 20 (terminal i).d (terminal i).u (terminal i).k (terminal i).a z w l s)
    (hg : StrictGas 20 (forsBytes (terminal i).d (terminal i).u (terminal i).k (terminal i).a l)
      (forsVerifier (terminal i).d (terminal i).u (terminal i).k (terminal i).a w l s)) : False := by
  have hl := length_ge_19 ha
  have adm := ha
  obtain ⟨hd, _, _, _, haz, _, _, _, _, _, _, secure⟩ := ha
  have hL := length_bound hd (strict20_bytes hg)
  have hz := (terminal_least_z i z haz).mp secure
  have h := List.all_eq_true.mp terminals_covered i (by simp)
  simp only [terminalCovered, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  have hm : l ∈ (lengthRows i).map LengthRow.length := by
    rw [h.1, List.mem_range'_1]
    exact ⟨hl, by omega⟩
  obtain ⟨r, hr, hrl⟩ := List.mem_map.mp hm
  exact tail_reject hrl.symm hz (h.2 r hr) adm hg

end FloorStudy.ForsExclusion20
