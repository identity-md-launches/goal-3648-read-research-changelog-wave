#!/usr/bin/env python3
"""Fresh typed-probe elaboration and six-kernel replay of the p=20 profiles.

--record deliberately refreshes the checked-in evidence after a source change.
The default verifies that evidence against a complete new run.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from floorcheck.run import ALLOWED, CheckError, OfflineBuild
from floorrelease.replay import (KERNELS, compare_reports, file_hash, read_report,
                                 replay, write_json)
from floorrelease.vendor.problem_check import require

MODULE = 'FloorStudy.Profiles20.Main'
THEOREM = 'FloorStudy.Profiles20.result'
PROBE = 'FloorStudy.Profiles20.Probe'


def pins():
    # The complete local transitive import graph is pinned, including the shared
    # unchanged model and credited prior; no gas exclusion is in this graph.
    build = OfflineBuild()
    build.check(PROBE)
    return {str(Path(*m.split('.')).with_suffix('.lean')):
            file_hash(ROOT / Path(*m.split('.')).with_suffix('.lean'))
            for m in sorted(build.done)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    source_pins = pins()
    require(not any('Exclusion' in p for p in source_pins), 'gas exclusion dependency')
    report = replay(MODULE, THEOREM)
    require(report['standalone_pass'], 'standalone replay failed')
    require(report['module'] == MODULE and report['theorem'] == THEOREM,
            'wrong selected declaration')
    require(set(report['kernels']) == {k[0] for k in KERNELS}, 'missing kernel outcomes')
    for name, outcome in report['kernels'].items():
        require(outcome['exit_code'] == 0 and outcome['export_hash'] == report['export_hash'],
                'kernel rejected or checked different bytes: ' + name)
    audit = report['audit']
    require(set(audit['axioms']) <= ALLOWED, 'disallowed closure axioms')
    require(THEOREM in audit['declaration_closure'], 'selected declaration absent from closure')
    rendered = audit['formal_statement'].encode('utf-8')
    require(len(rendered) == audit['rendered_utf8_bytes'] and
            hashlib.sha256(rendered).hexdigest() == audit['proposition_hash'],
            'rendered statement byte count/hash mismatch')
    evidence = HERE / 'report.json'
    statement = HERE / 'formal-statement.txt'
    sources = HERE / 'source-pins.json'
    if args.record:
        write_json(evidence, report)
        statement.write_bytes(rendered)
        write_json(sources, source_pins)
    else:
        compare_reports(report, read_report(evidence))
        require(statement.read_bytes() == rendered, 'rendered bytes differ')
        require(json.loads(sources.read_text()) == source_pins, 'local source pins differ')
    print('Verified FloorStudy.Profiles20.result: exact byte minimum; gas attainment upper bound.')
    print(f'Six kernels accepted; rendered UTF-8 bytes: {len(rendered)}; export SHA-256: {report["export_hash"]}')
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (CheckError, OSError, ValueError, TypeError, KeyError) as error:
        print('profiles20: ' + str(error), file=sys.stderr)
        sys.exit(1)
