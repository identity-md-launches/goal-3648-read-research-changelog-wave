# FORS+C strict gas exclusion at q_s = 2^16

Exported: `FloorStudy.ForsExclusion16.fors_gas_floor_16 :
∀ d u k a z w l s, FloorStudy.ForsAdmissible 16 d u k a z w l s →
127520 ≤ FloorStudy.trackGas (FloorStudy.forsBytes d u k a l) (FloorStudy.forsVerifier d u k a w l s)`.

Check: `python3 -B floorcheck/run.py FloorStudy.ForsExclusion16.Probe`.

* `Check.lean` — Boolean rejection reasons per shape `(d,u,k,a)` and `covered_true`
  (`decide +kernel`) over every byte-feasible shape with `k ≥ 2` (d < 10, u < 73,
  `k ≤ spare+1`, `a < min 23 (spare/(k-1))`). Binomials are computed as
  `descFactorial / factorial` (`chooseK_eq`).
* `Main.lean` — soundness of each reason from the unchanged model, using
  `FloorStudy.ForsBounds` (l ≥ 19, l*w ≥ 243, z ≤ 22, d*u ≤ 72), the 220 corners and the
  terminal `(h,k,a) = (15,9,16)` least secure z = 17 from `FloorStudy.ForsRows16`, and
  the k = 1 exact-risk rejection. Infinite radix/length/sum tails are discharged by the
  composition relaxation `w^l ≤ attempts · C(e+l-1, l-1)` with monotonicity in `e` and `l`;
  the terminal shape is rejected over all 27 lengths 19..45 via `l*w ≥ 248`.
* `simulate.py` — untrusted Python mirror of the checker (53,234 loop shapes: 30,734 fixed
  signing, 12,007 composition, 10,492 risk corner, 1 terminal).

The theorem characterizes the study's predicate, not a full security reduction.
