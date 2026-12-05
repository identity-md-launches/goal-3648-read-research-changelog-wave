import FloorStudy.GasWitness16.Main

namespace FloorStudy.GasWitness16.Probe
open _root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsCdf

theorem probe_attempts : cost (tree 9 17) 9 17 118 = 375097 := octopus_attempts

theorem probe_rejections : ∀ j : ℕ, 114 ≤ j → j < 118 →
    0 < count (tree 9 17) 9 j ∧ ¬ accepts (tree 9 17) 1 14 9 17 5 56 160 j :=
  supported_rejections

theorem probe_chooser : choice (tree 9 17) 1 14 9 17 5 56 160 118 := chooser

theorem probe_signing : porsSigning 1 14 9 17 5 56 160 118 = 9980271 := signing

theorem probe_admissible : PorsAdmissible 16 1 14 9 17 5 56 160 118 := gas_witness_16

theorem probe_profile : Feasible 16 3188 208 9980271 ∧ trackGas 3188 208 = 127520 :=
  gas_profile_16

#print axioms probe_attempts
#print axioms probe_rejections
#print axioms probe_chooser
#print axioms probe_signing
#print axioms probe_admissible
#print axioms probe_profile
end FloorStudy.GasWitness16.Probe
