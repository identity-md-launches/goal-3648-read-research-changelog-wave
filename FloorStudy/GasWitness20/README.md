# p=20 gas witness

`Main.lean` proves the concrete PORS+FP tuple
`(d,u,k,a,w,l,s,m) = (2,13,9,14,6,50,180,92)` admissible under
`FloorStudy.Model`. `gas_profile_20` gives
`Feasible 20 3672 272 8717353` and `trackGas 3672 272 = 147693`.
The model is the EF study's security predicate, not a full security reduction.

The numerical facts agree with the `p=20` row of
`certificates/attainment/witnesses.json`: the WOTS layer has
583311340952280327232898573684065 words and 1,385,678 grinding attempts;
the Octopus cutoffs 90, 91, 92 have 889,064, 495,270, 277,832 attempts.
The first two are supported and fail the chooser ratio; 92 is first accepted.
The security bound comes from `WitnessRisk.risk20` at `(p,h,k,a)=(20,26,9,14)`.

Check from the repository root:

```sh
python3 -B floorcheck/run.py FloorStudy.GasWitness20.Probe
```
