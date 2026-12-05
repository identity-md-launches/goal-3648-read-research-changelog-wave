# FloorStudy integration check

From the repository root, run:

```sh
python3 -B certificates/integration/check.py
```

The check exits 0 only if every step below passes. It exits 1 and prints
`Integration check failed: <reason>` when a theorem is missing, a statement or value
does not match, a forbidden axiom appears, or the toolchain cannot be obtained.

## Toolchain

The check uses Lean 4.36.0 and its bundled Lake. It looks for them in this order:
`$FLOORSTUDY_LAKE`, `lake` on `PATH` (an elan proxy works, since the copied
`lean-toolchain` selects v4.36.0), `$ELAN_HOME/bin`, `~/.elan/bin`, and
`test/scratch/floor-toolchains/lean-4.36.0-*/` or `test/scratch/lean-4.36.0-*/`.
A candidate is used only if `lake --version` reports `Lean version 4.36.0`.

If none is found, the check downloads the official release archive for the platform
from `github.com/leanprover/lean4/releases/tag/v4.36.0`. Supported archives are
darwin, darwin_aarch64, linux and linux_aarch64, as `.tar.zst` when `zstd` is present
and `.zip` otherwise. The archive is checked against the SHA-256 digest pinned in
`check.py` and unpacked under `test/scratch/floor-toolchains/`. No system or home
directory is modified.

The sources and the unchanged project pins (`lakefile.toml`, `lake-manifest.json`,
`lean-toolchain`) are copied to `test/scratch/floor-integration/`. Every Lake
artifact (`.lake/`, IR `.c` files, oleans) lands there, never in the repository
tree. Each manifest package is fetched shallowly at its pinned revision, with the
git directory under `.lake/package-gitdirs/`. Then `lake exe cache get` fetches
Mathlib's build cache for the imported Mathlib modules. The first run downloads about
0.6 GB of toolchain and about 3,200 cache files. Later runs reuse them.

## Steps

1. **Static** (standard library only):
   - `FloorStudy/Prior.lean` has the credited SHA-256 `029f285a…a9b1`, and
     `lean-toolchain` is v4.36.0.
   - `FloorStudy.lean` imports `FloorStudy.Prior`, `FloorStudy.Model` and
     `FloorStudy.Gas`. `Model` imports `Prior` and `Gas`. `Gas` imports no FloorStudy
     module.
   - `execNum`, `roundHalfEvenDiv`, `execGas`, `headlineGas` and `ratRoundHalfEven`
     are each declared exactly once, in `FloorStudy/Gas.lean`.
   - After comments and strings are stripped, no source contains `sorry`, `admit`,
     `native_decide`, `bv_decide`, an `axiom` declaration, `implemented_by`,
     `extern` or `unsafe`.
   - Each of the 78 exported names (34 Model, 44 Gas) is declared once in its module.
   - An exact `Fraction` replay of the metric over 0 ≤ H ≤ 450 matches a
     transcription of `roundHalfEvenDiv`. H = 230 is the only tie and gives 80784.
     Spot values: G(3188,208) = 127520, G(3672,272) = 147693, G(2792,449) = 167987,
     G(3000,450) = 171509, G(3204,316) = 148750.
2. **Lean build**: `lake build FloorStudy` elaborates the aggregate root, with
   `Prior`, `Model` and `Gas` imported together.
3. **Lean probe** (`IntegrationCheck.lean`, generated in the scratch project) restates
   the following statements with explicit types and closes each one with the
   exported term:

   ```lean
   byte_projection (p B : Nat) :
     (∃ H s, Feasible p B H s) ↔ (SignatureSize.pors p B ∨ SignatureSize.fors p B)
   byte_minima_16 : IsLeast {B : Nat | ∃ H s, Feasible 16 B H s} 2792
   byte_minima_20 : IsLeast {B : Nat | ∃ H s, Feasible 20 B H s} 3000
   byte_floor_16  : (∃ H s, Feasible 16 2792 H s) ∧ ∀ B H s, Feasible 16 B H s → 2792 ≤ B
   byte_floor_20  : (∃ H s, Feasible 20 3000 H s) ∧ ∀ B H s, Feasible 20 B H s → 3000 ≤ B
   feasible_box   : Feasible p B H s → H ≤ 450 ∧ s ≤ 10000000
   trackGas_eq_headlineGas (B H : Nat) : trackGas B H = headlineGas B H
   -- by rfl: trackGas B H = max (16*B + roundHalfEvenDiv (36117580 + 194204*H) 1000) (40*B)
   -- by rfl: roundHalfEvenMilli n = roundHalfEvenDiv n 1000
   trackGas_eq_rat (B H : Nat) : (trackGas B H : Int) =
     max (16 * (B : Int) + ratRoundHalfEven (36117.58 + 194.204 * (H : ℚ))) (40 * (B : Int))
   roundHalfEvenMilli_eq_ratRound (n : Nat) :
     (roundHalfEvenMilli n : Int) = ratRoundHalfEven ((n : ℚ) / 1000)
   execGas_230 : execGas 230 = 80784
   ratRoundHalfEven_230 : ratRoundHalfEven (36117.58 + 194.204 * ((230 : Nat) : ℚ)) = 80784
   exec_rational_230 : (36117.58 + 194.204 * ((230 : Nat) : ℚ)) = 80784.5
   trackGas_230 (B : Nat) : trackGas B 230 = max (16 * B + 80784) (40 * B)
   ```

   It also re-decides `execGas 230 = 80784`, both tie parities
   (`roundHalfEvenMilli 2500 = 2`, `3500 = 4`), both sides of a midpoint, and the
   calibration and floor-witness gas values. A `run_cmd` reports the defining module
   of `execGas`, `headlineGas` and the other gas definitions. The check requires
   `FloorStudy.Gas` for the canonical gas definitions and `FloorStudy.Model` for
   `trackGas`, `roundHalfEvenMilli` and `Feasible`.
4. **Axioms**: there is one `#print axioms` report for each of 96 declarations:
   `SignatureSize.full_word_minima`, the 78 exports and the 17 probe theorems. Each
   must depend only on `propext`, `Classical.choice` and `Quot.sound`. A missing
   report, which means a missing theorem, fails the check.

The byte minima apply to the domain documented in
[FloorStudy/SOURCES.md](../../FloorStudy/SOURCES.md), which is full-word WOTS+C
capacity with the floor-length limitation kept. The check verifies compatibility
of the interface. It does not prove a universal gas floor or source-domain
equivalence.
