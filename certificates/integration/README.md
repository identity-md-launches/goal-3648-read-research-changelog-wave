# FloorStudy integration check

From the repository root, run:

```sh
python3 -B certificates/integration/check.py
```

Use Lean 4.36.0 and its bundled Lake. The check also recognizes
the official Linux release extracted under `test/scratch/lean-4.36.0-linux/`.
Lake builds the aggregate module from source copies and the unchanged project
pins under `test/scratch/floor-integration/`. On first use Lake may fetch the
pinned dependencies and Mathlib's build cache. The build, cache and generated
Lean probe live under the scratch directory.

The probe checks these exported statements by elaboration:

```lean
byte_projection (p B : Nat) :
  (∃ H s, Feasible p B H s) ↔ (SignatureSize.pors p B ∨ SignatureSize.fors p B)

byte_minima_16 : IsLeast {B : Nat | ∃ H s, Feasible 16 B H s} 2792
byte_minima_20 : IsLeast {B : Nat | ∃ H s, Feasible 20 B H s} 3000

trackGas_eq_headlineGas (B H : Nat) : trackGas B H = headlineGas B H
execGas_230 : execGas 230 = 80784
```

It derives the rational gas formula for `trackGas`, independently reduces
`execGas 230`, and exercises both tie parities and the sides of a midpoint.
The checker requires a Lean axiom report for each listed export and probe
theorem. The allowed transitive dependencies are `propext`, `Classical.choice`,
and `Quot.sound`. The byte minima apply to the domain documented in
[FloorStudy/SOURCES.md](../../FloorStudy/SOURCES.md).
