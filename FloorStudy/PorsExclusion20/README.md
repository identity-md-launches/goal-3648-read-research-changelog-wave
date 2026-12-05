# q20 PORS+FP gas exclusion

`Main.lean` exports

```lean
FloorStudy.PorsExclusion20.gas_floor :
  ∀ d u k a w l s m : ℕ,
    FloorStudy.PorsAdmissible 20 d u k a w l s m →
    147693 ≤ FloorStudy.trackGas (FloorStudy.porsBytes d u k m l)
      (FloorStudy.porsVerifier d u k m w l s)
```

The model and credited prior theorem file are imported unchanged. The theorem
characterizes the study's security predicate within its signer and verifier
caps; it is not a full security reduction. `trackGas` uses raw verifier hashes
and exact nearest-even rounding.

The data come from `certificates/pors-exclusion/q20/data/certificate.json`
(SHA-256 `bc4ca5b9c9f75b32de1f698e6f4c316c036e6f03fe3db27ee34b9d105f9a8f40`).
The ordered `PairData` list checks all 4,620 geometry pairs. The four terminal
classes have 3,958 gas, 27 signer, 113 empty-chooser, and 136 risk records.
The 386 split records are checked against the exported risk endpoints. The
`Cutoffs` module also checks every recorded split-pair layer cutoff. The
stronger previously proved `PorsBounds.length_ge_19` eliminates every
certificate length below 19. `ShapeDomain` checks that precisely 1,140 split
shapes remain, and `LengthCoverage` checks the 8,998 retained length values
against the direct strict-gas filter. Its three data chunks check every length
reason. The original certificate's 48 explicit radices and 267 deficits are
checked in `RadixData`, `LeafData`, `LeafNumeric`, and `ChooserLeaves`. The latter
checks all 91 exact chooser leaves, including every earlier rejection in each
20-step chooser window. `LeafCoverage` connects the finite records to every
admissible tuple in the original unbounded domain.

Check from the repository root:

```sh
python3 -B floorcheck/run.py FloorStudy.PorsExclusion20.Probe
```

The typed probe independently restates the theorem and prints its axioms.
