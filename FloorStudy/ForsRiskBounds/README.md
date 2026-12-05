# Exact FORS risk enclosure interface

Import `FloorStudy.ForsRiskBounds.Main`. All declarations are in
`FloorStudy.ForsRiskBounds`. Credit for the exact risk, shared model, and
prior certificates remains with **Hrishikesh Huilgolkar**. `Prior.lean` and
configuration are unchanged.

This component proves directed enclosure and rejection interfaces, not a
universal byte or gas floor. Other targets must prove coverage and check
all records. The theorem concerns the study's predicate, not a full
security reduction.

## Domain and source correspondence

The intended eventual floor domain is 16-byte digests, `q_s=2^p` for
`p∈{16,20}`, all positive `d,u` with `h=d*u` (including `d=1`), positive
`k,a`, `z≥a`, every integer `w≥2`, positive **full-word** lengths `l` with
`w^l≥2^128`, and nonempty WOTS target-sum layers. Caps are expected
signing hashes ≤10,000,000 and **raw** verifier hashes `H≤450`. The full-word
length restriction remains; no claim covers partial-word encodings.
The headline objective is
`max(16B+round_even((36117580+194204H)/1000),40B)`.
The calibrated Sage operation count (FORS raw H+1) and calibrated operation
coefficients must remain distinct from the headline raw-H metric. No gas
calculation is needed to prove this risk component.

Sources:

* [Pinned costs.sage](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage)
  and [security.sage](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/security.sage).
* [Credited prior certificates](https://github.com/hrishikeshio/post-quantum-signatures/tree/7022c7f96f20e2d224ebe1f016d4411ca336cdb1/certificates/all-radix-gas).
* Local `certificates/fors-exclusion/model.py`: `risk_interval`,
  `down_power`, `up_power`; `replay.py`: corner dominance and terminal
  `z_min` comparisons; `data/q16.json`, `data/q20.json`: encoded endpoints.

`exactRisk` is an abbreviation for
`B_6ab44e74fe43fd553502bd600d8e240f749d2968486d4c6861b8d8a599f2db7e.ForsRisk.risk`,
the very same function used by `FloorStudy.ForsAdmissible`. There is no
free risk parameter or assumed security result.

**Zero-term distinction:** the prior function includes `r=0`; at `k=1`
its value is 1 because `0^0=1`. Python deliberately omits this term.
`effectiveRisk` is the actual `r≥1` expectation, defined from the same
binomial mass and hit function. It is equal to `exactRisk` for `k≥2` and
is always at most `exactRisk`. At `k=1` it equals
`1-(1-2^-h)^q`. Both endpoint functions use the Python correction.
Consequently a lower enclosure rejects the shared model even at `k=1`,
but an upper enclosure certifies the shared model only for `k≥2`.
`k1_effective_reject` proves the separate coarse rejection even for the
corrected expectation when `q≥1` and `h+z<128`; `k1_reject` transfers it
to the shared model. No change to `Prior.lean` is needed or hidden.

## Construction and exported statements

`Arithmetic.lean` proves floor/ceiling division and nonnegative scaled
multiplication soundness. `downSq`/`upSq` square with directed rounding;
`powerLo`/`powerHi` first divide `s*num/den` outwards and then square `p`
times, yielding an enclosure for `(num/den)^(2^p)` at scale `s>0`.
These are the `q=2^p` specialization of Python's binary powering. The
final accumulator multiplication by the scale is exact. For `s>0`,
`ceilDiv n s = (n+s-1)/s` is exact ceiling division.

`Expansion.lean` proves the binomial generating-function identity by
induction on q and the `(k-1)+1` term expansion by the binomial theorem:

```
exactRisk q h k a =
  sum (j=0..k-1) (-1)^j * choose(k-1,j) *
    (1-2^-h + 2^-h * (1-2^-a)^j)^q
```

`partial_sum_le` permits any subset of supported `r` values, with the zero
term excluded. `rounded_partial_sum_le` permits natural per-term rounded
lower bounds on these *exact* binomial terms. `effective_nonneg` and
`risk_nonneg` justify lower clipping at zero.

`Interval.lean` uses numerator
`(2^h-1)*(2^a)^j+(2^a-1)^j` and denominator `2^h*(2^a)^j`.
The numerator is Python's `denom-aj+(leaves-1)^j` written without natural
subtraction underflow. `base_ratio` proves its correspondence to the base
in the identity. Negative coefficients reverse the lower/upper endpoints.
The sums are represented in ℚ (integer-valued), avoiding truncation of
negative intermediate sums; clipping at `0` and `s` matches Python.

The central exported theorems, for natural inputs, are:

```
effective_interval (hs : 0<s) (p h k a) (hk : 0<k) :
  lower s p h k a ≤ s * effectiveRisk (2^p) h k a ∧
  s * effectiveRisk (2^p) h k a ≤ upper s p h k a

lower_sound (hs : 0<s) (p h k a) (hk : 0<k) :
  lower s p h k a ≤ s * exactRisk (2^p) h k a

upper_sound (hs : 0<s) (p h k a) (hk : 2≤k) :
  s * exactRisk (2^p) h k a ≤ upper s p h k a

Secure p h k a z := exactRisk (2^p) h k a * 2^128 ≤ 2^z
secure_iff : Secure p h k a z ↔ exactRisk (2^p) h k a ≤ 2^z/2^128
```

`lower_reject` uses **strict** `s*2^z < lower*2^128`.
`upper_secure` uses **nonstrict** `upper*2^128 ≤ s*2^z`.
`risk_antitone` reuses the exact prior monotonicity theorem:
`h≤H → k≤K → a≤A → exactRisk q H K A ≤ exactRisk q h k a`.
`corner_implication` adds `z≤Z` and transfers strict rejection from
`(H,K,A,Z)` to `(h,k,a,z)`.

## Certificate schemas for later exclusion targets

Decode hexadecimal strings to natural literals; set `s=2^512`.
No JSON parsing, Python execution, or assumed data hash has proof authority.
Both certificate predicates have executable `Decidable` instances.

For `[H,m,A,Z,hex_lower]`, construct:

```
CornerCertificate s p H m A Z low :=
  0<s ∧ 0<m ∧ low ≤ lower s p H (m+1) A ∧ s*2^Z < low*2^128
```

`corner_certificate cert hk hh hm ha hz` concludes `¬Secure p h k a z`
when `0<k`, `h≤H`, `k-1≤m`, `a≤A`, `z≤Z`. This is precisely replay's
componentwise dominance on `(h,k-1,a,z)`.
`corner_not_admissible` concludes the negation of the corresponding
`FloorStudy.ForsAdmissible` tuple. Recorded numerators may be weaker than
the computed enclosure, so soundness requires ≤ rather than equality;
the sample endpoints also check exact equality to their JSON values.

For a terminal shape `[d,u,k,a]`, set `h=d*u`, `z=z_min`, and decode
`risk_interval=[low,high]`. Construct:

```
TerminalCertificate s p h k a z low high :=
  0<s ∧ 2≤k ∧ a≤z ∧ low≤lower s p h k a ∧
  upper s p h k a≤high ∧ high*2^128≤s*2^z ∧
  (z=a ∨ s*2^(z-1)<low*2^128)
```

`terminal_certificate cert` yields
`∀ t, a≤t → (Secure p h k a t ↔ z≤t)`.
`least_secure_z` offers the same conclusion directly from computed
endpoint comparisons. If `z=a`, there is no permitted predecessor;
otherwise strict rejection at `z-1` and monotonicity cover every smaller
permitted exponent. Equality at z is accepted.

## Reproducible checks and limits

Run from the repository root using the unchanged Lean 4.36.0 pins:

```
lake build FloorStudy.ForsRiskBounds.Main
```

`Examples.lean` is part of that build. It kernel-checks nonexact rounding,
`risk(1,1,2,1)=1/4`, coincident lower/upper endpoints, the k=1 zero-term
regression, equality acceptance at z=126 and strict rejection at z=125,
and the exact least-z equivalence. It also checks the first supplied
corner and first supplied terminal of **each** q16/q20 dataset, verifies
the corner lower numerators exactly, and applies the interface to obtain
actual rejection and least-z results. These are interface tests, not a
replacement for complete record and domain coverage.

Axiom auditing can use `#print axioms` on `lower_sound`, `upper_sound`,
`corner_not_admissible`, `terminal_certificate`, and the sample results.
Only `propext`, `Classical.choice`, `Quot.sound` are permitted; no added
axioms or unchecked numerical proof mechanisms are used.

Remaining obligations owned by other targets: instantiate/check every
220/264 corner record and every terminal record; prove finite cost-domain
coverage, length/radix and signing bounds, and compose the result with
attainment and other signature families. A six-kernel validation run and
a cryptographic security reduction are not claimed here.
