import FloorStudy.PorsExclusion20.LeafSchema

namespace FloorStudy.PorsExclusion20

open _root_.B_44ba4ee757088e968f41dd9ba027c54c8b1afaeb692c10e911cced2d813f05bd

theorem probe_attempts_eq {w l s D t : ℕ}
    (hlive : 0 < Fintype.card (PorsRadix.layer w l s))
    (hD : PorsBounds.deficit w l s = D)
    (hc : WordCounts.ceilAttempts w l D = t) :
    PorsRadix.attempts w l s = t :=
  attempts_eq_of_deficit hlive hD hc

#print axioms probe_attempts_eq

end FloorStudy.PorsExclusion20
