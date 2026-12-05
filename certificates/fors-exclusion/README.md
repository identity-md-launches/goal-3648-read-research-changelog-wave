# FORS+C strict gas exclusions

The supplied finite certificates exclude **G < 127,520 at q_s = 65,536** and
**G < 147,693 at q_s = 1,048,576**, in the explicitly defined effective-FORS,
full-capacity WOTS+C study model. The replay found no counterexample. These
are reproducible integer certificates with a written coverage argument;
they are **not Lean/kernel-certified theorems or a cryptographic security
reduction**. Neither an exact FORS minimum nor the PORS part of a global floor
is claimed here.

The domain includes every positive layer count dividing the positive height,
`k=1` as well as `k>=2`, `a>=1`, `z>=a` (including `z=a`), every integer radix
`w>=2`, every positive length with `w^l>=2^128`, and every attainable WOTS sum.
The caps are 10,000,000 expected signing hashes and **450 raw verifier hashes**.
The objective is exactly
`max(16B + round_even((36117580 + 194204H)/1000), 40B)`.

| Check stage | q_s = 65,536 | q_s = 1,048,576 |
|---|---:|---:|
| Byte-bounded `(d,u,k,a)` shapes after global length/pair bounds | 23,571 | 32,236 |
| Rejected by minimum signing cost | 1,071 | 1,567 |
| Rejected by a WOTS composition upper bound | 12,007 | 15,249 |
| Shapes requiring risk coverage | 10,493 | 15,420 |
| Directed risk corners | 220 | 264 |
| Shapes excluded by those corners | 10,492 | 15,395 |
| Exact remaining shapes | 1 | 25 |
| Remaining length intervals | 27 | 600 |
| Intervals closed by signing cost | 27 | 296 |
| Intervals closed by WOTS composition bound | 0 | 304 |
| Radices requiring exact digit enumeration | 0 | 0 |
| Counterexamples | 0 | 0 |

The counts alone are not the argument. [PROOF.md](PROOF.md) derives coverage
of the unbounded inputs before pruning, proves each elimination rule,
specifies the data format, and lists all 26 remaining shapes. The JSON files
contain numerical risk witnesses and a reason for every remaining length's
entire radix interval. The checker reconstructs the cost domain independently
of the generator's traversal, checks every risk inequality and covering box,
and refuses missing cases.

## Replay

From the checkout root, Python 3.12+ and its standard library suffice. No
network, Sage, build tool, credentials, or cached scratch files are needed:

```sh
python3 -B certificates/fors-exclusion/replay.py
python3 -B certificates/fors-exclusion/test_certificate.py
```

To regenerate into disposable scratch space and compare exact bytes:

```sh
python3 -B certificates/fors-exclusion/generate.py --output-dir test/scratch/fors-regenerated
cmp certificates/fors-exclusion/data/q16.json test/scratch/fors-regenerated/q16.json
cmp certificates/fors-exclusion/data/q20.json test/scratch/fors-regenerated/q20.json
```

`generate.py --logq 16` or `--logq 20` selects one budget. Its default output
directory is `certificates/fors-exclusion/data/`. The generator is deterministic;
no timing, host paths, or random seeds enter the certificates. `replay.py`
accepts explicit certificate paths and an optional `--record PATH`. Checks
remain active under `python3 -O`.

The optional source correspondence check downloads only the five pinned files
listed in [sources.json](sources.json), verifies their SHA256 values, and
evaluates selected source functions with documented arithmetic adapters:

```sh
python3 -B certificates/fors-exclusion/check_sources.py --download --source-dir test/scratch/fors-sources
```

This is **not a literal Sage execution**. It checks bytes, raw hashes, signing
work, the calldata maximum, and `ops=H+1`, with exact rational division and
explicit `l`; the extra-zero signer is the source signer plus
`2*(2^z-2^a)`. Source-extracted security functions are checked against exact
small binomial sums. No repository initialization code is evaluated.

## Sources and conventions

The pinned [cost model](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage)
supplies bytes, expected signing work, and raw verification hashes. Its
calibrated FORS operation count is **H+1**, and its regression coefficients
are longer decimals. This assignment instead specifies raw H and the exact
short decimals above; those two metrics are deliberately kept separate.
All calldata bytes are charged as nonzero, and the 21,000 transaction base
is excluded. The two benchmark caps are task constraints, not Sage constants.

The generic [security routine](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/security.sage)
provides the binomial expectation. The effective `k-1` trees and forced-zero
factor follow the pinned [deployment analysis, §3](https://github.com/nconsigny/SPHINCs-/blob/213a5539ddffb3d1678d15ac9fed3e0299237931/docs/SECURITY-ANALYSIS.md#3-forsc-forced-zero--effective-k--6-review-c13-x-f1-not-a-defect).
The exact finite expectation is used, not a floating-point return value or
the generic routine's unchanged `k`-tree risk. Full-capacity arbitrary `l`
and `z>=a` are explicit extensions requested by this item; the literal Sage
length helper is floor-log and its FORS+C signer uses `z=a`.

The [pinned prior integer search](https://github.com/hrishikeshio/post-quantum-signatures/tree/7022c7f96f20e2d224ebe1f016d4411ca336cdb1/certificates/all-radix-gas/fors)
is prior art for the coefficient formula, finite bounds, and directed risk
arithmetic. This deliverable adds explicit `k=1` coverage, strict-objective
certificates, dominating risk boxes, terminal radix-tail evidence, a separate
coverage replay, and boundary/tampering tests. It does not import the prior
scripts or trust their reported minima.

## Recorded validation and remaining obligations

[replay-record.json](replay-record.json) identifies the certificate hashes,
checks that passed, counts, and checks not performed.
[source-check-record.json](source-check-record.json) records the source
correspondence checks and adapters. [validation.json](validation.json) records
the commands actually run, test result, reproducibility comparison, and
assertion-independent replay. The 15 tests include exact Fraction comparisons,
512-to-768-bit enclosure checks, strict/equality boundaries, coefficient
brute force, missing/tampered certificate rejection, and positive prior-art
witnesses above the requested cutoffs. The exact-digit fallback is exercised
by a positive test even though these exclusions do not require it.

Lean still needs the source-model correspondence, finite-coverage lemmas,
binomial identity and monotonicity, directed-arithmetic soundness, rounding
and composition bounds, and the checked interpretation of the supplied
certificate. [PROOF.md](PROOF.md#lean-obligations) gives the obligations in
dependency order. No Lean or six-kernel validation was run.
