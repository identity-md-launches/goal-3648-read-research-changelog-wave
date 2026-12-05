# Offline proof probe checker

From the repository root:

```sh
python3 -B floorcheck/run.py FloorStudy.VerifyBase.Probe
```

The runner verifies the pinned Prior source digest, reads package names from
the checked-in manifest, and invokes the fetched Lean compiler directly.
It discovers direct imports with Lean's own header parser, builds local
dependencies in topological order, and elaborates the requested probe from
source. No Lake resolution or build is performed. The fetch directories
remain read-only. Each invocation creates a fresh build in
`test/scratch/floorcheck-*`. No previous compiled project file is used.
The manifest's Cli package has no prebuilt library in the supplied fetch;
its library path is included, and an actual missing import is an error.

A probe module should contain named theorems with independently written
expected types and explicit proofs applying the declarations under test.
Print axioms for each with `#print axioms theoremName`. The runner
requires these reports, checks their allowlist, then imports the compiled
probe into a separate Lean audit to verify theorem identities and axiom
dependencies. For VerifyBase it requires the four specific probe names.

For replay tools, import `OfflineBuild` from `floorcheck.run`.
`build = OfflineBuild(); build.check(module)` performs the same cold check.
`build.build` is the scratch olean root, `build.env` contains the matching
LEAN_PATH and pinned compiler PATH, and `build.done` lists compiled local
modules. `build.export(*args, **kwargs)` invokes the pinned leanexport
with that environment (kwargs are passed to subprocess.run). Use this
same build rather than invoking Lake. The checker itself does not claim
six-kernel replay; that is a separate target.

The probes validate the study's predicate and exact gas metric, not a
full cryptographic security reduction.
