import FloorStudy.GasWitness20.Main

namespace FloorStudy.GasWitness20.Probe
open _root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsCdf
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsRadix

theorem probe_word_count : Fintype.card (layer 6 50 180) =
    583311340952280327232898573684065 := word_count

theorem probe_word_attempts : attempts 6 50 180 = 1385678 := word_attempts

theorem probe_attempts : cost (tree 9 14) 9 14 92 = 277832 := octopus_attempts

theorem probe_rejections : ∀ j : ℕ, 90 ≤ j → j < 92 →
    0 < count (tree 9 14) 9 j ∧ ¬ accepts (tree 9 14) 2 13 9 14 6 50 180 j :=
  supported_rejections

theorem probe_chooser : choice (tree 9 14) 2 13 9 14 6 50 180 92 := chooser

theorem probe_signing : porsSigning 2 13 9 14 6 50 180 92 = 8717353 := signing

theorem probe_admissible : PorsAdmissible 20 2 13 9 14 6 50 180 92 := gas_witness_20

theorem probe_profile : Feasible 20 3672 272 8717353 ∧ trackGas 3672 272 = 147693 :=
  gas_profile_20

#print axioms probe_word_count
#print axioms probe_word_attempts
#print axioms probe_attempts
#print axioms probe_rejections
#print axioms probe_chooser
#print axioms probe_signing
#print axioms probe_admissible
#print axioms probe_profile
end FloorStudy.GasWitness20.Probe
