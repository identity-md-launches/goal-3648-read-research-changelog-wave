# Gas witness at p = 16

`Main.lean` combines the landed `WordCounts`, `OctopusCounts` and
`WitnessRisk` bridges with the unchanged `FloorStudy.Model` and credited
Hrishikesh Huilgolkar `Prior.lean`.

The parameters `(d,u,k,a,w,l,s,m) = (1,14,9,17,5,56,160,118)` give:

* `word_count`: 1295964608183054071268961816955863 words;
* `word_attempts`: 1070847 WOTS attempts;
* `octopus_attempts`: 375097 Octopus attempts;
* `supported_rejections`: each cutoff 114 through 117 is supported but fails
  the strict chooser inequality;
* `chooser`: cutoff 118 is the first acceptance;
* `signing`: exactly 9980271 signing hashes;
* `gas_witness_16 : FloorStudy.PorsAdmissible 16 1 14 9 17 5 56 160 118`;
* `gas_profile_16 : FloorStudy.Feasible 16 3188 208 9980271 ∧
  FloorStudy.trackGas 3188 208 = 127520`.

The resulting five-tuple is `(3188,208,127520,9980271,65536)`.
Gas uses the model's exact nearest-even rounding on raw verifier hashes.
This is attainment under the study's predicate, not a full security reduction
or a proof excluding lower gas values.

Run from the repository root:

```
python3 -B floorcheck/run.py FloorStudy.GasWitness16.Probe
python3 -B certificates/attainment/check.py
```

The latter independently replays the checked-in JSON certificate (both rows).
`Probe.lean` independently restates the six principal exported propositions
and prints their axioms for the checker's imported-environment audit.
