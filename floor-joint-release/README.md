# Joint replay record

`python3 -B floor-joint-release/check.py` independently checks the selected
declaration `FloorStudy.Joint.Main.result` and the typed probe
`FloorStudy.Joint.Probe.probe_result`. It pins the unchanged `Prior.lean`, all
seven joint proof imports, the four `IsLeast` clauses, four witness tuples,
benchmark caps, exact nearest-even `trackGas`, and the allowlist
`propext`, `Classical.choice`, `Quot.sound`.

The complete export/baseline/semantic rendering and six-kernel replay is
performed by `floorrelease/replay.py` when the supplied Lean application is
functional. The checked-in manifest is deliberately concise and records the
source digests and exact five-tuples:

* q=2^16: (2792,449,167987,9698479,65536), (3188,208,127520,9980271,65536)
* q=2^20: (3000,450,171509,9903881,1048576), (3672,272,147693,8717353,1048576)

The theorem characterizes the study predicate, not a full cryptographic
security reduction. Hosted semantic admission remains separate from the
standalone result and uses the 32,768-byte cap (20,000-byte target).
