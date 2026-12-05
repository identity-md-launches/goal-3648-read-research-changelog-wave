# Coverage and sound pruning implications

## Statement and source interpretation

Fix `(q,G0)` to `(65536,127520)` or `(1048576,147693)`. Quantify over integers

```
h >= 1, d >= 1, d divides h, k >= 1, a >= 1, z >= a,
w >= 2, l >= 1, w^l >= 2^128,
0 <= S <= l(w-1), nu(w,l,S) > 0.
```

Here `l` is independent of `w`; it need not be the shortest full-capacity
length. No power-of-two radix assumption, upper bound on the inputs, separate
grinding cap, minimum constant-sum layer cardinality, or `d>=2` assumption is
made. In particular full capacity means **`w^l >= 2^128`, not `nu >= 2^128`**.
The restrictions are expected signing hashes `T<=M=10000000`, raw verifier
hashes `H<=450`, effective risk `sigma<=2^-128`, and strict objective `G<G0`.

Set `u=h/d`, `m=k-1`, `F=m(a+1)`, and `e=l(w-1)-S`. Digit complementation is
a bijection, so `nu(w,l,S)=nu(w,l,e)`, where

```
nu(w,l,e) = [x^e](1+x+...+x^(w-1))^l
           = sum_j (-1)^j C(l,j) C(e-jw+l-1,l-1).
B = 32 + 4d + 16(F+h+dl).
H = 2 + h + F + d(e+2).
C_HT = d[2^u(lw+2)-1].
C_F  = m(3*2^a-1)+1.
T = C_HT + C_F + 2*2^z + d*ceil(w^l/nu).
E(H) = round_even((36117580+194204H)/1000).
G(B,H) = max(16B+E(H),40B).
R ~ Bin(q,2^-h).
sigma = 2^-z sum_(r=1..q) P(R=r) [1-(1-2^-a)^r]^m.
```

For `m=0` the sum is `P(R>=1)`, **not 1**. The preimage term is exactly
`2^-128`; thus the study's max-with-preimage predicate at 128 bits is
equivalent to `sigma<=2^-128`. We use the exact finite sum, rather than the
Sage routine's precision-dependent stopping rule and floating-point bit count.

These are mathematical lifts of the pinned study definitions:

| Definition | Pinned source |
|---|---|
| 16-byte digest, counters, randomness; 5M hashes/second conversion | [costs.sage:37-67](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L37) |
| All-nonzero calldata maximum, excluding transaction base | [costs.sage:98-168](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L98) |
| WOTS digit count and source length helper | [costs.sage:304-347](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L304) |
| B | [costs.sage:430-469](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L430) |
| T at z=a | [costs.sage:509-606](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L509) |
| Raw H | [costs.sage:641-700](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L641) |
| Calibrated FORS operation count H+1 | [costs.sage:702-734](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/costs.sage#L702) |
| Binomial mass, generic FORS leaf risk, max with preimage | [security.sage:83-152](https://github.com/nconsigny/EVM-SPHINCs-Parameters/blob/00d4244949b27dd5e419d988037f55918b8aa7a6/security.sage#L83) |
| Effective m=k-1 and forced-zero factor | [deployment analysis:103-135](https://github.com/nconsigny/SPHINCs-/blob/213a5539ddffb3d1678d15ac9fed3e0299237931/docs/SECURITY-ANALYSIS.md#L103) |

The task explicitly changes the source floor-log length helper to full-capacity
arbitrary `l`, and permits `z>=a`. Extra zeroes replace the source `2*2^a`
cost by `2*2^z` and multiply risk by the full `2^-z`. The generic security
function's `k`-tree risk is not silently reused. Nor is the calibrated
`H+1` substituted for raw `H`: the source coefficients
`36117.58115183245, 194.2041884816754` differ from this task's exact short
coefficients. The signer/verifier caps are benchmark constraints supplied by
the task. No statement about physical EVM execution, WOTS-reuse security,
QROM security, or a full reduction follows from this optimization predicate.

## 1. Coverage of the original unbounded inputs

All summands of T are nonnegative, `C_F>=1`, and `ceil(w^l/nu)>=1`. Therefore
`C_HT+d*ceil(w^l/nu) >= d*2^u(lw+2)`. In particular `T>=2*2^u`,
`T>=2*2^z`, and `T>=w`. Consequently the deliberately loose bounds

```
1 <= u <= 22,  1 <= a <= z <= 22,  2 <= w <= M
```

cover every candidate. A stronger initial bound on u is possible, but is not
needed. These bounds do not come from a guessed search range.

The strict objective gives `40B<G0`, hence `B<=Bmax=floor((G0-1)/40)`.
Using `h>=d`, `l>=1`, `F>=0`, and `a>=1` gives

```
B >= 32+36d,  B >= 52+16l,  B >= 68+32(k-1).
```

Thus `d<=floor((Bmax-32)/36)`, `l<=floor((Bmax-52)/16)`, and
`k<=1+floor((Bmax-68)/32)`. The raw hash cap gives `H>=5+e`, so
`0<=e<=445`. Since `S=l(w-1)-e`, there is no remaining unbounded sum input.
At this point the original domain already maps into an explicitly finite
integer rectangle. All subsequent operations only prune this rectangle.

For every positive `l` in that rectangle let `w0(l)` be the least integer
with `w0(l)^l>=2^128`. Binary search uses integer powers; replay additionally
checks `(w0-1)^l<2^128<=w0^l`. Ignoring digit upper bounds gives

```
nu(w,l,e) <= C(e+l-1,l-1) <= C(445+l-1,l-1).
```

The signer constraint implies `w^l<=M*nu`. A length with
`w0(l)^l>M*C(445+l-1,l-1)` is therefore impossible at **every** radix and
sum. This eliminates precisely `l=1..18` in both profiles. The retained
length tables give `l>=19` and `lw>=243`. These lower bounds need not be
attained by the same `(w,l)`; using both independently remains a relaxation.

Every remaining `(d,u)` must satisfy

```
32+4d+16d(u+19) <= Bmax,
d[2^u(243+2)-1]+d+5 <= M.
```

Here `5=1+2*2^1` accounts for the minimum FORS fixed work and grinding.
The checker reconstructs every `(d,u)` in the original rectangle and rejects
it only upon failure of one of these inequalities. This yields:

| q | Bmax | Initial d max | Initial l max | Initial k max | Retained lengths | Retained pairs | Maximum h=du |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 65536 | 3187 | 87 | 195 | 98 | 177 | 94 | 72 |
| 1048576 | 3692 | 101 | 227 | 114 | 209 | 110 | 84 |

`k=1` is now excluded without a numerical approximation. A specified one of
the q trials hits with probability `2^-h`, so `P(R>=1)>=2^-h`. Therefore
`sigma>=2^-(h+z)>=2^-94` or `2^-106`, respectively, each strictly greater
than `2^-128`. This uses the correct `r>=1` convention and covers every a,
every extra-zero setting, and every WOTS choice in that branch.

## 2. Cost partition for k>=2

For an eligible pair `(d,u)`, define

```
room = floor((Bmax-32-4d)/16) - h,
C_low = d[2^u(243+2)-1].
```

The byte inequality is `m(a+1)+dl<=room`. The remaining domain is consequently

```
2 <= k <= 1+floor((room-19d)/2),
1 <= a <= min(22, floor((room-19d)/(k-1))-1),
19 <= l <= L = floor((room-m(a+1))/d).
```

These ranges are intervals with empty intervals omitted. The replay traverses
the larger global k,a rectangle and checks the byte inequality explicitly,
independently of the generator's smaller loop limits.

For each such shape apply the following implications in order:

1. **Fixed signing work.** If `C_low+C_F+d+2*2^a>M`, all WOTS choices and
   all `z>=a` fail. Otherwise `free=M-C_F-C_low-d` implies
   `z<=zmax=floor(log2(floor(free/2)))`. This exponent is computed by integer
   bit length in generation and by testing every exponent `a..22` in replay.
2. **Raw hash/gas interval.** Define `J(B)` as the largest integer `H` in
   `0..450` with `G(B,H)<G0`, or `-1`. Monotonicity of rounding and positive
   coefficients makes this an interval. `J` is obtained by binary search
   in generation and a direct finite scan in replay. At the smallest size
   `B0=32+4d+16(h+F+19d)`, set
   `v=floor((J(B0)-2-h-F)/d)-2`. Every candidate has `e<=v`; negative v
   rejects the whole shape.
3. **Composition bound.** Let
   `Amax=floor((M-C_F-C_low-2*2^a)/d)`. Every candidate obeys
   `w^l<=Amax*nu<=Amax*C(v+L-1,L-1)`. The last inequality follows because
   unbounded composition counts are nondecreasing in both e and positive l.
   If this product is below `2^128`, the whole shape fails full capacity.

Each cheap rejection is checked as an integer inequality by replay. Its
parameter interval is specified by the formulas above, rather than storing
tens of thousands of repetitive rows. The remaining shapes are individually
covered by a risk box or a terminal record; neither a count nor a hash of an
enumeration substitutes for that coverage check.

## 3. Directed risk certificates and dominance

For `m>=1`, let `U(h,m,a)` denote the expectation before grinding. Expanding
the m-th power and using the binomial probability generating function gives

```
U = sum_(j=0..m) (-1)^j C(m,j) b_j^q,
b_j = 1 - 2^-h + 2^-h(1-2^-a)^j
    = (2^h*2^(aj)-2^(aj)+(2^a-1)^j)/(2^h*2^(aj)).
```

This is a finite identity with m+1 terms, not an asymptotic approximation.
The `R=0` contribution vanishes only for `m>=1`. The implementation has a
separate `m=0` formula `1-(1-2^-h)^q` to preserve this boundary.

Let `Q=2^512`. A rational base `n/d` is enclosed by
`floor(Qn/d)/Q` and `ceil(Qn/d)/Q`. Binary powering rounds every multiplication
down for the lower endpoint and up for the upper endpoint. All bases and
products are nonnegative; monotonicity of multiplication proves enclosure
inductively. A negative summand uses the upper power for the lower sum, and
the lower power for the upper sum. Intersecting with `[0,1]` is sound because
U is an expectation of a value in that interval. Hence the returned integers
`Lrisk,Urisk` satisfy `Lrisk/Q<=U<=Urisk/Q`. No term is dropped and no
floating-point comparison is used.

For fixed q, U is nonincreasing in h, m, and a: increasing h decreases the
binomial success probability, coupled trial by trial; the forge function is
nondecreasing in R, lies in `[0,1]`, decreases with a, and its m-th power
decreases with m. Multiplication by `2^-z` also decreases risk with z.

A certificate corner `[hc,mc,ac,zc,Lrisk]` is accepted only if its recomputed
directed lower bound equals Lrisk and

```
Lrisk * 2^128 > Q * 2^zc.
```

Any shape whose `(h,k-1,a,zmax)` is componentwise at most that corner is
insecure for **every** allowed z and WOTS choice. The checker verifies this
componentwise relation for each covered shape. The generator chooses
componentwise maximal points to compress the data; maximality and the
generator's frontier selection are not trusted by the checker. A corner
that does not prove insecurity is never used to reject its box.

This leaves 1 shape at q=65536 and 25 shapes at q=1048576. The corner counts
are 220 and 264, covering 10,492 and 15,395 cost shapes respectively.

## 4. Terminal intervals, including all extra zeroes and sums

For each remaining shape the file contains a directed interval for U and an
integer `z_min`. Replay checks

```
a <= z_min <= zmax,
Urisk * 2^128 <= Q * 2^z_min,
z_min=a OR Lrisk * 2^128 > Q * 2^(z_min-1).
```

Thus this is the exact least secure permitted z, not a heuristic estimate.
All smaller z are insecure. All larger z have identical bytes and verifier
hashes and greater signing work. Any feasible WOTS choice at a larger z
would also be feasible at `z_min`; it is sufficient to exclude the latter.
In particular `z=a` is included, whether rejected by risk or tested as the
least secure value. No extra-zero work is treated as free.

For each retained length `19<=l<=L`, compute its exact B and
`D=floor((J(B)-2-h-F)/d)-2`. A negative D rejects the entire length. Otherwise
every admissible deficit belongs to `0..min(D,l(w-1))`. Starting at `w0(l)`,
define

```
A(w) = floor((M-C_F-d[2^u(lw+2)-1]-2*2^z_min)/d).
```

There are two terminal reasons:

* **signing:** `A(w0)<1`. The available attempts cannot even pay one WOTS
  attempt per layer, and A is nonincreasing as w grows.
* **composition:** `w0^l>A(w0)*C(D+l-1,l-1)`. The left side is increasing
  with w and A is nonincreasing, while the composition upper bound is fixed.
  Every larger radix therefore fails as well. This bounds all attainable
  sums; no unimodality of the bounded-digit coefficients is assumed.

In these two actual certificates every tail starts at the least radix.
There are **no radices before a tail** and no exact digit enumeration is
needed. For completeness, the generator/checker support an interval before
the tail: every radix and every permitted deficit is then counted by exact
inclusion-exclusion in generation and independent polynomial multiplication
in replay. A passing tuple is returned as a counterexample. A test exercises
this path at the known `(3348,230,134352,9813885,65536)` witness, above the
requested q=65536 cutoff, and verifies strict exclusion at its exact gas
value versus inclusion when the strict threshold is raised by one.

The exact terminal shapes are below. Every row represents all `z_min..zmax`
and all lengths `19..L`; these are residual shapes after the stated
relaxations, not feasible witnesses. Radices below `w0(l)` fail capacity;
all radices at or above it are rejected by the supplied length records.

| log2(q) | h | d | k | a | z_min | zmax | L |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16 | 15 | 1 | 9 | 16 | 17 | 17 | 45 |
| 20 | 20 | 2 | 8 | 17 | 19 | 21 | 41 |
| 20 | 20 | 2 | 9 | 15 | 21 | 22 | 40 |
| 20 | 22 | 2 | 8 | 16 | 20 | 21 | 43 |
| 20 | 22 | 2 | 8 | 17 | 17 | 21 | 40 |
| 20 | 22 | 2 | 9 | 14 | 21 | 22 | 43 |
| 20 | 22 | 2 | 10 | 13 | 18 | 22 | 40 |
| 20 | 24 | 2 | 7 | 18 | 18 | 20 | 45 |
| 20 | 24 | 2 | 8 | 16 | 16 | 21 | 42 |
| 20 | 24 | 2 | 9 | 14 | 16 | 21 | 42 |
| 20 | 24 | 2 | 10 | 12 | 21 | 21 | 43 |
| 20 | 24 | 2 | 11 | 11 | 21 | 21 | 42 |
| 20 | 26 | 2 | 7 | 18 | 18 | 19 | 44 |
| 20 | 26 | 2 | 8 | 15 | 19 | 21 | 45 |
| 20 | 26 | 2 | 8 | 16 | 16 | 21 | 41 |
| 20 | 26 | 2 | 9 | 13 | 20 | 21 | 45 |
| 20 | 26 | 2 | 9 | 14 | 14 | 21 | 41 |
| 20 | 26 | 2 | 10 | 12 | 17 | 21 | 42 |
| 20 | 26 | 2 | 11 | 11 | 16 | 21 | 41 |
| 20 | 26 | 2 | 12 | 10 | 17 | 21 | 40 |
| 20 | 26 | 2 | 13 | 9 | 20 | 21 | 41 |
| 20 | 28 | 2 | 8 | 15 | 16 | 19 | 44 |
| 20 | 28 | 2 | 9 | 13 | 17 | 19 | 44 |
| 20 | 28 | 2 | 10 | 12 | 14 | 19 | 41 |
| 20 | 28 | 2 | 11 | 11 | 12 | 19 | 40 |
| 20 | 28 | 2 | 13 | 9 | 16 | 19 | 40 |

At q=65536 all 27 length intervals fail signing. At q=1048576, 296 fail
signing and 304 fail the composition inequality. These complete the finite
partition; there is no uncovered shape, radix, sum, or extra-zero interval.
This establishes the stated computational exclusions in the defined model.
It does not establish a witness at either cutoff or an exact FORS minimum.

## 5. Proof-data schema and trust boundary

`data/q16.json` and `data/q20.json` are ordinary UTF-8 JSON. They contain:

* Exact model/budget identifiers and derived finite bounds, retained length
  least-radix pairs, and retained `(d,u)` pairs.
* `k1_risk_lower_exponent`, checked to be hmax+22 and strictly below 128.
* `risk_corners`: `[h,m,a,z,hex_lower]`. The denominator is `2^512`.
* `terminals`: `shape=[d,u,k,a]`, `length_max`, `z_max`, `z_min`, directed
  `risk_interval=[hex_lower,hex_upper]`, and `lengths` records.
* Each length record is `[l,D,tail_start,reason,exact_radices]`. The last
  array is empty here. If nonempty, its rows are
  `[w,e_max,first_argmax_nu,hex_max_nu]`; replay recomputes every coefficient
  through e_max and requires contiguous coverage before the tail.
* Exact counts and a counterexample array, both recomputed by replay.

Hex strings encode nonnegative integers exactly; JSON floating point is
never used for proof arithmetic. Data ordering and generation are
deterministic. SHA256 records identify data; they are not proofs of its truth.
The checker does not invoke the generator, trust its counts, trust a corner
to be a frontier, or use `assert` for certificate acceptance. Its broad k,a
enumeration, linear gas inversion, explicit exponent scan, and polynomial
digit counter provide some independence. The model's global bound and risk
functions are shared, so this is not two fully independent proof engines.
The written implications and arithmetic tests are essential to the present
trust boundary. Python execution itself has no kernel authority.

## Lean obligations

The following remain unformalized; no Lean file or six-kernel result is
claimed by this item.

1. Define the integer/rational parameter domain, B/H/T, strict rounded gas,
   and effective binomial predicate. Prove the source correspondence with
   the explicit full-capacity and extra-zero extensions. Keep generic FORS,
   effective FORS, raw H, and calibrated H+1 distinct.
2. Prove digit complementation, the coefficient/cardinality formula, the
   unbounded-composition upper bound and its monotonicity, and the equivalence
   `ceil(w^l/nu)<=A` iff `w^l<=A*nu` for positive integers.
3. Prove rounding monotonicity and the strict objective inversion; derive
   all global bounds from the original unbounded inputs, including the
   `k=1` branch, all positive divisors d, and arbitrary nonminimal lengths.
4. Prove the binomial generating-function identity, the separate m=0 case,
   expectation bounds, and monotonicity in h,m,a,z by binomial coupling and
   pointwise inequalities. No monotonicity in the WOTS sum is assumed.
5. Prove fixed-point floor/ceiling powering and alternating-sum enclosure,
   and implement a kernel-checkable interpretation of the supplied dyadic
   endpoints. Discharge all 484 strict risk-corner comparisons.
6. Prove that the cost intervals, dominating boxes, and 26 terminal records
   cover every case; discharge the 627 terminal inequalities and the
   least-secure-z boundary comparisons. Check partition completeness, not
   only a final zero counter. Exact digit counting is not needed for these
   two certificate instances, though the generic checker supports it.
7. Compose the exclusions with any separately proved attaining witnesses
   and other signature families if a broader gas-floor theorem is desired.
   That composition and its six-kernel validation belong to the other work
   items. The resulting theorem still characterizes this study predicate;
   a full security reduction is a separate research obligation.
