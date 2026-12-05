# PORS+FP strict-exclusion certificate, q_s = 2^16 (G < 127,520)

**Result.** In the Lean model of `FloorStudy/Model.lean` (`PorsAdmissible 16 …`), no PORS+FP tuple
has track gas G = max(16B + round_even((36117580+194204H)/1000), 40B) < 127,520. Here H is the raw
verifier hash count (not the calibrated Sage `ops`). The domain covers every d,u ≥ 1, k,a ≥ 1, every
integer radix w ≥ 2, every full-word length with w^l ≥ 2^128, every attainable digit sum, and the
exact Octopus chooser. Caps are 10^7 signing hashes and 450 raw verifier hashes. The certificate has
0 survivors: the replay found no feasible point below the cut. This is a checked finite certificate
plus a written reduction ([PROOF.md](PROOF.md)). It is **not** yet a Lean theorem and not a
cryptographic security reduction. It characterises the EF study's predicate only.

```sh
python3 -B certificates/pors-exclusion/q16/check.py          # replay (~7 min, stdlib only, offline)
python3 -B certificates/pors-exclusion/q16/generate.py --output-dir test/scratch/q16
cmp certificates/pors-exclusion/q16/data/q16.json test/scratch/q16/q16.json
```

`check.py` does not import `generate.py`. It performs these checks:

1. It verifies Prior.lean's SHA-256 and 10 definition fragments.
2. It brute-forces the Octopus counts against the literal `choices` list, and the layer counts.
3. It checks gas calibration and the attainment witness's chooser.
4. It replays the full interval tree. Each level must partition its natural domain to ∞, and every
   reason is re-derived.
5. It recomputes the reason counts and compares the SHA-256 with `data/manifest.json`.
6. It runs 9 tamper tests: deleted root and deep intervals, a moved risk boundary, a weakened risk
   term count, a moved radix tail, a fake survivor, a relabelled reason, an altered count, and an
   altered byte. Every one must be rejected.

Files: `generate.py` (generator), `check.py` (independent replay), `data/q16.json`
(certificate, schema in PROOF.md), `data/manifest.json`, `vendor/` (credited prior sources by
Hrishikesh Huilgolkar and excerpts of the Lean definitions, with SHA256SUMS). The proof obligations
that remain for Lean are listed at the end of PROOF.md.
