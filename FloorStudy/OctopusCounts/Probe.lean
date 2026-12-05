import FloorStudy.OctopusCounts.Traces

/-! Typed probe for target octopus-counts: each statement is restated here and
closed by the exported declaration. -/

namespace FloorStudy.OctopusCounts.Probe

open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsCdf
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsCapacity
open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.TermPors
open _root_.B_3be2981825033a588d747e679db63c4ae4414b02e739aac0b23e0aec806efe85.PorsModel

open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd.PorsOctopus

theorem probe_fast_eq_count (k a m : ℕ) :
    FloorStudy.OctopusCounts.fastCount k a m = count (tree k a) k m :=
  FloorStudy.OctopusCounts.fastCount_eq_count k a m

theorem probe_fastWith_eq_count {B s k a m : ℕ} (hs : k*(a+k.log2+1) < s) (hm : m < s)
    (hB : (2*(k*2^a))^k + 1 < B) :
    readCount B (B^s) k m
      (FloorStudy.OctopusCounts.growPack B (B^s) ((B^s)^(k+1)) a k.log2 (k - 2^k.log2)) =
      count (tree k a) k m :=
  FloorStudy.OctopusCounts.fastWith_eq_count hs hm hB

theorem probe_growPack_eq (B X cut a n e : ℕ) :
    FloorStudy.OctopusCounts.growPack B X cut a n e = pack B X cut (grow a n e) :=
  FloorStudy.OctopusCounts.growPack_eq B X cut a n e

theorem probe_leaves_tree {k : ℕ} (a : ℕ) (hk : 0 < k) : leaves (tree k a) = k*2^a :=
  FloorStudy.OctopusCounts.leaves_tree a hk

theorem probe_height_tree_le (k a : ℕ) : height (tree k a) ≤ a+k.log2+1 :=
  FloorStudy.OctopusCounts.height_tree_le k a

theorem probe_attempts_ceiling {T : Shape} {k a m : ℕ} (hc : 0 < count T k m) :
    binom (k*2^a) k ≤ cost T k a m * count T k m ∧
      cost T k a m * count T k m < binom (k*2^a) k + count T k m :=
  FloorStudy.OctopusCounts.attempts_ceiling hc

theorem probe_support_mono {T : Shape} {k i j : ℕ} (h : i ≤ j) (hi : 0 < count T k i) :
    0 < count T k j :=
  FloorStudy.OctopusCounts.support_mono h hi

theorem probe_trace16 :
    (9-1)*17-22 = 114 ∧
    leaves (tree 9 17) = 1179648 ∧
    binom (9*2^17) 9 = 12189773472376794717912264438305398978561985085440 ∧
    0 < count (tree 9 17) 9 114 ∧
    count (tree 9 17) 9 114 = 3364940236800263238778741881208277261484032 ∧
    cost (tree 9 17) 9 17 114 = 3622583 ∧
    count (tree 9 17) 9 115 = 5980220306918571649620626083202896211607552 ∧
    cost (tree 9 17) 9 17 115 = 2038349 ∧
    count (tree 9 17) 9 116 = 10571743184358187242267869328920067094740992 ∧
    cost (tree 9 17) 9 17 116 = 1153053 ∧
    count (tree 9 17) 9 117 = 18586824254667499201553732564678306603073536 ∧
    cost (tree 9 17) 9 17 117 = 655829 ∧
    count (tree 9 17) 9 118 = 32497708478716516262133498433013263338962944 ∧
    cost (tree 9 17) 9 17 118 = 375097 :=
  FloorStudy.OctopusCounts.trace16

theorem probe_trace20 :
    (9-1)*14-22 = 90 ∧
    leaves (tree 9 14) = 147456 ∧
    binom (9*2^14) 9 = 90801489931839956755924649077045739929600 ∧
    0 < count (tree 9 14) 9 90 ∧
    count (tree 9 14) 9 90 = 102131648953693871165841193784328192 ∧
    cost (tree 9 14) 9 14 90 = 889064 ∧
    count (tree 9 14) 9 91 = 183337577899101592991831407256944640 ∧
    cost (tree 9 14) 9 14 91 = 495270 ∧
    count (tree 9 14) 9 92 = 326821890900201289947108204322242560 ∧
    cost (tree 9 14) 9 14 92 = 277832 :=
  FloorStudy.OctopusCounts.trace20

#print axioms probe_fast_eq_count
#print axioms probe_fastWith_eq_count
#print axioms probe_growPack_eq
#print axioms probe_leaves_tree
#print axioms probe_height_tree_le
#print axioms probe_attempts_ceiling
#print axioms probe_support_mono
#print axioms probe_trace16
#print axioms probe_trace20

end FloorStudy.OctopusCounts.Probe
