import FloorStudy.ByteProfiles.Main
import FloorStudy.GasWitness16.Main
import FloorStudy.GasWitness20.Main
import FloorStudy.ForsExclusion16.Main
import FloorStudy.ForsExclusion20.Main
import FloorStudy.PorsExclusion16.Main
import FloorStudy.PorsExclusion20.Main

/-!
# Joint byte and gas floors (Track 1, full-word model)

One closed theorem `FloorStudy.Joint.result` over the unchanged `FloorStudy.Feasible`
(`FloorStudy/Model.lean`, built on the credited prior proof `FloorStudy/Prior.lean`
by Hrishikesh Huilgolkar). It states, at q_s = 2^16 and q_s = 2^20:

* the byte floors `IsLeast {B | ∃ H T, Feasible p B H T}` at 2792 / 3000
  (credited: `FloorStudy.byte_minima_16/20`, i.e. the prior `SignatureSize.full_word_minima`,
  via `FloorStudy.ByteProfiles.byte_profile_16/20`);
* the gas floors `IsLeast {g | ∃ B H T, Feasible p B H T ∧ g = trackGas B H}` at
  127520 / 147693, with attainment from the gas candidates
  `FloorStudy.GasWitness16/20.gas_profile_16/20` and the lower bound obtained by case-splitting
  the original `Feasible` union into PORS+FP and FORS+C and applying
  `PorsExclusion16/20.gas_floor` and `ForsExclusion16.fors_gas_floor_16` /
  `ForsExclusion20.gas_floor`;
* the four concrete feasible profiles with their exact `trackGas`
  (nearest-even rounding of 36117.58 + 194.204 H):
  - p=16 byte-optimal: (B,H,T) = (2792, 449, 9698479), gas 167987;
  - p=16 gas-optimal:  (3188, 208, 9980271), gas 127520;
  - p=20 byte-optimal: (3000, 450, 9903881), gas 171509;
  - p=20 gas-optimal:  (3672, 272, 8717353), gas 147693;
* the separation of the two optimal sets, exhibited by these witnesses: the byte-optimal
  witness is not gas-optimal (its gas exceeds the gas floor) and the gas-optimal witness is
  not byte-optimal (its bytes exceed the byte floor).

`H` is the raw verifier hash count (≤ 450) and `T` the expected signing hashes (≤ 10,000,000).
This characterizes the study's predicate, not a full security reduction.
-/

namespace FloorStudy.Joint

/-- Gas lower bound at q_s = 2^16: case split on the original `Feasible` union and apply
    the two family exclusions. -/
theorem gas_lower_16 {B H T : ℕ} (h : Feasible 16 B H T) : 127520 ≤ trackGas B H := by
  rcases h with ⟨d,u,k,a,w,l,s,m,adm,rfl,rfl,-⟩ | ⟨d,u,k,a,z,w,l,s,adm,rfl,rfl,-⟩
  · exact PorsExclusion16.gas_floor d u k a w l s m adm
  · exact ForsExclusion16.fors_gas_floor_16 d u k a z w l s adm

/-- Gas lower bound at q_s = 2^20: case split on the original `Feasible` union and apply
    the two family exclusions. -/
theorem gas_lower_20 {B H T : ℕ} (h : Feasible 20 B H T) : 147693 ≤ trackGas B H := by
  rcases h with ⟨d,u,k,a,w,l,s,m,adm,rfl,rfl,-⟩ | ⟨d,u,k,a,z,w,l,s,adm,rfl,rfl,-⟩
  · exact PorsExclusion20.gas_floor d u k a w l s m adm
  · exact ForsExclusion20.gas_floor d u k a z w l s adm

theorem gas_minima_16 :
    IsLeast {g : ℕ | ∃ B H T, Feasible 16 B H T ∧ g = trackGas B H} 127520 :=
  ⟨⟨3188, 208, 9980271, GasWitness16.gas_profile_16.1, GasWitness16.gas_profile_16.2.symm⟩,
   fun _ ⟨_, _, _, hf, hg⟩ => hg ▸ gas_lower_16 hf⟩

theorem gas_minima_20 :
    IsLeast {g : ℕ | ∃ B H T, Feasible 20 B H T ∧ g = trackGas B H} 147693 :=
  ⟨⟨3672, 272, 8717353, GasWitness20.gas_profile_20.1, GasWitness20.gas_profile_20.2.symm⟩,
   fun _ ⟨_, _, _, hf, hg⟩ => hg ▸ gas_lower_20 hf⟩

/-- **Joint byte and gas floors under the study's predicate (full-word model).**
    For p = 16 and p = 20: the byte floor, the gas floor, the two concrete profiles
    attaining them with exact track gas, and the witness-level separation showing the
    byte-optimal and gas-optimal sets differ. Characterizes the study's predicate, not a
    full security reduction. -/
theorem result :
    -- q_s = 2^16
    (IsLeast {B : ℕ | ∃ H T, Feasible 16 B H T} 2792 ∧
     IsLeast {g : ℕ | ∃ B H T, Feasible 16 B H T ∧ g = trackGas B H} 127520 ∧
     Feasible 16 2792 449 9698479 ∧ trackGas 2792 449 = 167987 ∧
     Feasible 16 3188 208 9980271 ∧ trackGas 3188 208 = 127520 ∧
     127520 < trackGas 2792 449 ∧ 2792 < 3188) ∧
    -- q_s = 2^20
    (IsLeast {B : ℕ | ∃ H T, Feasible 20 B H T} 3000 ∧
     IsLeast {g : ℕ | ∃ B H T, Feasible 20 B H T ∧ g = trackGas B H} 147693 ∧
     Feasible 20 3000 450 9903881 ∧ trackGas 3000 450 = 171509 ∧
     Feasible 20 3672 272 8717353 ∧ trackGas 3672 272 = 147693 ∧
     147693 < trackGas 3000 450 ∧ 3000 < 3672) := by
  obtain ⟨bf16, bg16, bl16⟩ := ByteProfiles.byte_profile_16
  obtain ⟨bf20, bg20, bl20⟩ := ByteProfiles.byte_profile_20
  obtain ⟨gf16, gg16⟩ := GasWitness16.gas_profile_16
  obtain ⟨gf20, gg20⟩ := GasWitness20.gas_profile_20
  exact ⟨⟨bl16, gas_minima_16, bf16, bg16, gf16, gg16, by rw [bg16]; decide, by decide⟩,
         ⟨bl20, gas_minima_20, bf20, bg20, gf20, gg20, by rw [bg20]; decide, by decide⟩⟩

/-- Witness separation, restated as set statements: at each p the byte-optimal witness
    lies off the gas-optimal level and the gas-optimal witness lies off the byte floor. -/
theorem optimal_sets_differ :
    (trackGas 2792 449 ≠ 127520 ∧ (3188 : ℕ) ≠ 2792) ∧
    (trackGas 3000 450 ≠ 147693 ∧ (3672 : ℕ) ≠ 3000) := by
  obtain ⟨⟨-,-,-,-,-,-,h1,-⟩,⟨-,-,-,-,-,-,h2,-⟩⟩ := result
  exact ⟨⟨Nat.ne_of_gt h1, by decide⟩, ⟨Nat.ne_of_gt h2, by decide⟩⟩

end FloorStudy.Joint
