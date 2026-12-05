# attainment-data: PORS+FP witness-certificate generator

Reproducible, stdlib-only Python certificate generator for the two PR-142
PORS+FP gas candidates (item `attainment-data`, batch `floor-certificates`).

## Run it

```
python3 certify.py
```

No third-party dependencies; Python 3's standard library only (`math`,
`fractions`, `json`). Deterministic: re-running produces byte-identical
`witnesses.json`.

## Files

- `gas_model.py` — exact-integer EIP-7623 gas floor `G(B,H)`, both branches
  (`16B + round_half_even(...)` and `40B`), round-half-to-even on exact
  rational coefficients (no floating point).
- `wots_digitsum.py` — exact WOTS+C digit-sum count `nu(w,l,S)` via
  inclusion-exclusion, and the exact expected per-layer grinding attempt
  count `ceil(w^l / nu)`.
- `pors_geometry.py` — PORS leaf/tree geometry, exact `sig_bytes`, exact
  `verifier_hashes`, exact `h_pors_fixed` and the non-Octopus part of
  `h_hyper_exp` (hypertree + WOTS+C grinding signer cost).
- `clipped_risk.py` — rigorous, clipped-and-tail-bounded upper bound on the
  PORS+FP forgery risk predicate (`qhitprob` x `p_forge_pors_fp`, clipped at
  `r_max`, remainder bounded by a multiplicative Chernoff tail bound), and
  `first_accepted_cutoff`: the smallest `r_max` at which that bound certifies
  risk `<= 2^-128`.
- `certify.py` — entry point; builds both witness certificates, runs the
  replay checks against the published witnesses, runs a detection test
  (perturbing `S` and `m` by `+/-1`), and writes `witnesses.json`.
- `witnesses.json` — generated output of the last `certify.py` run (checked
  in so the certificate's claims are inspectable without re-running).

## Scope and citations

Formulas are reconstructed from, and cross-checked exactly against, two
sources (verbatim quoting avoided for license/length reasons; see
`result.md` for the detailed citation of which formula came from where):

- nconsigny/EVM-SPHINCs-Parameters @ `00d4244949b27dd5e419d988037f55918b8aa7a6`,
  `costs.sage` (`compute_nu`, `compute_signing_time`,
  `compute_verification_time`, `calldata_floor_gas` /
  `compute_total_verify_gas`) and `security.sage` (`p_forge_pors_fp`,
  `qhitprob`, `compute_security`).
- hrishikeshio/post-quantum-signatures @
  `7022c7f96f20e2d224ebe1f016d4411ca336cdb1`,
  `certificates/all-radix-gas/pors/{README.md,results.json,min_gas.py}` —
  the two published witnesses this certificate replays and the exact
  decimal gas-model coefficients (`36117.58115183245`,
  `194.2041884816754`, round-half-to-even).

See `result.md` for what was exactly replayed vs. what is a derived
rigorous bound, and the open proof obligation (the Octopus `mmax` grinding
sub-term of signer work is solved algebraically from the published total
rather than independently recomputed from `octopus_pmf.py`'s PMF
recursion).
