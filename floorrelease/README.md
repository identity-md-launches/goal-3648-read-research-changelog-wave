# Offline six-kernel replay

Run from the repository root with the supplied Lean 4.36.0 and Mathlib bundles in
`.imd/fetch`. The driver uses `floorcheck.run.OfflineBuild` for fresh elaboration.
It requires Python 3.10 or later and makes no network requests.

```sh
python3 -B floorrelease/replay.py --self-check
python3 -B floorrelease/replay.py --module FloorStudy.Model \
  --theorem FloorStudy.trackGas_230 --output test/scratch/track-gas-release
python3 -B floorrelease/replay.py --verify-report test/scratch/track-gas-release/report.json
```

`--self-check` independently elaborates
`FloorRelease.trackGas_230` against the imported declaration and prints its
axioms. The declaration selected for the six kernels is
`FloorStudy.trackGas_230` from `FloorStudy.Model`. The self-check also compares
the fresh report with [the recorded result](trackGas_230.report.json).

```lean
∀ B : Nat, FloorStudy.trackGas B 230 = max (16 * B + 80784) (40 * B)
```

For another theorem, pass its defining local module and fully qualified name.
The driver checks ownership in Lean before exporting. A dependency's theorem
must be selected from that dependency's own module. The output directory must
be empty. With no `--output`, the driver prints the path to a fresh directory
under `test/scratch`.

The driver elaborates at trust 0 and exports the selected theorem, its
dependencies, and the protocol's primitive and axiom anchors as NDJSON 3.1.
Each kernel receives the same `proof.ndjson`. Its binary, exit code and input
hash are recorded in `report.json`, with stdout and stderr in its own log.
The report's declaration closure follows the selected theorem's type and
proof, including the declarations they depend on. Export anchors outside
that closure are excluded from its axiom set.

The baseline exporter imports the pinned libraries reached by the build
with a library-only Lean search path. It reads `proof.ndjson` as data to
select names to export into `baseline.ndjson`. The semantic audit compares
matching declarations, checks the axiom allowlist and rejects unsafe
dependencies. Local definitions used by the theorem statement are included
in the canonical rendering in `formal-statement.txt`. The report records the
rendered statement's SHA-256, canonical statement and definition closure
hashes, and exact UTF-8 byte count. Save these artifacts alongside the report
when preserving evidence from a run.

A rejected kernel or audit causes exit 1. `--verify-report` rebuilds from
source, reruns the kernels and audit, and requires every field to match the
recorded report. It also checks the proof, baseline and rendered statement
when these artifacts accompany the report. Verification treats logs as
diagnostics.

Standalone acceptance and hosted size eligibility are independent report
fields. The hosted size calculation uses the 32,768-byte limit and flags
whether the rendering is under the 20,000-byte target. The offline render
bound is 16 MiB. The driver runs on local source in the caller's environment.
The hosted service has its own isolation and admission checks. The floor
study formalizes the supplied SPHINCS- study predicate. A full cryptographic
security reduction is outside its scope.

## Vendored protocol sources

The baseline exporter is verbatim from `lean/full_lean/ExportBaseline.lean`
at the protocol commit. The semantic parser and auditor are from
`lean/full_lean/export.py` at the same commit, with a package-relative utility
import and a configurable render cap whose default remains 32,768. The
three required utilities are extracted from `lean/problem_check.py`.
The anchor list and kernel invocations follow `scripts/verify_full_lean.py`.
[Protocol sources at 5c34c5d6](https://github.com/MuncleUscles/pnp.fun/tree/5c34c5d6d50e8e4da0932cbbf3d692315ea662f7)
