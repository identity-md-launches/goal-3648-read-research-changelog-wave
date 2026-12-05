# p=20 standalone witness certificate

`FloorStudy.Profiles20.result` in `Main.lean` has type:

```lean
FloorStudy.Feasible 20 3000 450 9903881 ∧
FloorStudy.trackGas 3000 450 = 171509 ∧
FloorStudy.Feasible 20 3672 272 8717353 ∧
FloorStudy.trackGas 3672 272 = 147693 ∧
IsLeast {B : ℕ | ∃ H T, FloorStudy.Feasible 20 B H T} 3000
```

The exact `(B,H,G,T,q_s)` profiles are `(3000,450,171509,9903881,1048576)`
and `(3672,272,147693,8717353,1048576)`. The former attains the proved byte
minimum. The latter is **gas attainment and an upper bound**, not a universal
gas minimum. No gas exclusion module is imported.

The underlying PORS+FP witness parameters `(d,u,k,a,w,l,S,m)` are
`(2,12,8,16,22,29,450,95)` and `(2,13,9,14,6,50,180,92)` respectively.
Both satisfy the unchanged `FloorStudy.Model` predicate, including its exact
chooser, signing cap of 10,000,000 and raw verifier cap of 450.
`Feasible` ranges over both signature families, all positive `d,u`, all allowed
FORS parameters and full-word WOTS parameters with capacity at least `2^128`.
Gas uses exact nearest-even rounding and raw verifier hashes, via the shared
`trackGas` implementation. These theorems characterize the study predicate;
they do not establish a full cryptographic security reduction or equivalence
to every floating-point Sage behavior.

Run from the repository root:

```sh
python3 -B FloorStudy/Profiles20/check.py
```

The check invokes `floorcheck` to freshly elaborate the independent typed
`Probe.lean` and audit its axioms, then invokes `floorrelease` to freshly export
`FloorStudy.Profiles20.result` at trust 0 and run all six supplied kernels on
the same NDJSON bytes. It compares the regenerated report, complete local
source pins and rendered UTF-8 statement bytes with the ordinary files here.
The report contains the export SHA-256, six actual exit codes, semantic and
baseline hashes, closure, and axiom audit. The only allowed axioms are
`propext`, `Classical.choice`, and `Quot.sound`. Large generated exports and
kernel logs remain diagnostic scratch output; the checker always regenerates
them rather than trusting stored outcomes. `--record` explicitly refreshes
report, statement and source pins following a reviewed source change.

`source-pins.json` records SHA-256 for every local module in the typed probe's
import graph. This includes the unchanged `Model.lean`, `Gas.lean` and
`Prior.lean`. The latter is Hrishikesh Huilgolkar's credited `Global.lean` at
`e82a5546f5642c3bc4c13f1f6fbf7de74be4140b`, SHA-256
`029f285a94d25602a04e10039d40add292cfb5b36197faa4cf70bcd06a27a9b1`.
The replay report pins Lean 4.36.0 commit
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and replay protocol
`5c34c5d6d50e8e4da0932cbbf3d692315ea662f7`.
The source study is `nconsigny/EVM-SPHINCs-Parameters` at
`00d4244949b27dd5e419d988037f55918b8aa7a6`; see `FloorStudy/SOURCES.md`
for exact source/model differences and the attribution map.

Outstanding obligation: universal gas exclusion, owned by other targets.
No failing case for this witness certificate is known; a universal lower-bound
claim is intentionally absent from its type.

## Recorded replay outcome

All six kernels exited 0 on the same 54,215,757-byte NDJSON export, SHA-256
`8d65a38b54cd2cc9e7c64ee0564cd0a2bb91c6fbfca2bdbc2059e166c18c9fc8`.
The semantic audit checked a closure of 10,513 declarations and found exactly
`Classical.choice`, `Quot.sound`, and `propext`. The delivered rendered
statement is 87,583 UTF-8 bytes. **Standalone replay passes; hosted size
eligibility fails** because this exceeds the 32,768-byte hosted cap. The
certificate makes no hosted-admission claim.

A complete fresh check can take tens of minutes on the supplied environment;
`con-ron` dominates the observed runtime. Kernel logs and the fresh export are
kept under the printed `test/scratch/floorcheck-*/replay` directory.
