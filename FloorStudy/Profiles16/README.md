# p = 16 profile certificate

`FloorStudy.Profiles16.result` states, in order, `Feasible 16 2792 449
9698479`, `trackGas 2792 449 = 167987`, minimality of 2792 in the byte
projection of `Feasible 16`, `Feasible 16 3188 208 9980271`, and
`trackGas 3188 208 = 127520`. Thus the respective (B,H,G,T,q_s) tuples
are (2792,449,167987,9698479,65536) and
(3188,208,127520,9980271,65536). Both witnesses are PORS+FP. Their
(d,u,k,a,w,l,s,m) parameters are respectively (2,12,9,13,24,28,480,83)
and (1,14,9,17,5,56,160,118).

The byte minimum is proved; 127520 is a gas upper bound until universal
exclusion of lower values is established. The first unresolved case is a
feasible point with `trackGas B H < 127520`; no such case is exhibited here.
The theorem concerns the study predicate in `FloorStudy.Model`, not a full
cryptographic security reduction. In particular the formal full-word domain
and other differences from the original Sage study are documented in
`FloorStudy/SOURCES.md`.

Run `python3 -B FloorStudy/Profiles16/check.py` from the repository root.
It cold-builds the independent typed probe using floorcheck, then invokes
floorrelease to export the selected theorem, run all six kernels, audit the
semantic declaration closure and regenerate the record and rendered statement.
The generated report and rendering must match the files here exactly. The
record is pending completion of the first six-kernel replay; see
`audit-summary.json` for the completed preliminary audit. All six
kernel exit codes and export hashes, the actual export hash and the allowed
axioms are checked. The optional `--record` mode replaces these files from a
fresh replay; review any changes before using them as a new baseline. The
rendered statement exceeds the hosted 32768-byte limit; standalone replay
and hosted eligibility are distinct.

Source pins: Lean 4.36.0 commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`,
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, replay protocol
`5c34c5d6d50e8e4da0932cbbf3d692315ea662f7`, prior `Global.lean` by
Hrishikesh Huilgolkar (SHA-256
`029f285a94d25602a04e10039d40add292cfb5b36197faa4cf70bcd06a27a9b1`),
and study `nconsigny/EVM-SPHINCs-Parameters@00d4244949b27dd5e419d988037f55918b8aa7a6`.
