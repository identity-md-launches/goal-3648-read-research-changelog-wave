#!/usr/bin/env python3
"""Cold-check the typed probe and reproduce the pinned six-kernel record."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
MODULE = 'FloorStudy.Profiles16.Main'
THEOREM = 'FloorStudy.Profiles16.result'
KERNELS = {'leanchecker', 'leanchecker-paranoid', 'lean4lean', 'nanoda_bin', 'con-leche', 'con-ron'}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def run(*args):
    subprocess.run([sys.executable, '-B', *args], cwd=ROOT, check=True)

def main():
    run('floorcheck/run.py', 'FloorStudy.Profiles16.Probe')
    scratch = ROOT / 'test/scratch'
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='profiles16-', dir=scratch) as tmp:
        output = Path(tmp) / 'replay'
        run('floorrelease/replay.py', '--module', MODULE, '--theorem', THEOREM, '--output', str(output))
        fresh = json.loads((output / 'report.json').read_text())
        assert fresh['module'] == MODULE and fresh['theorem'] == THEOREM
        assert fresh['standalone_pass'] is True
        assert set(fresh['kernels']) == KERNELS
        actual_hash = hashlib.sha256((output / 'proof.ndjson').read_bytes()).hexdigest()
        assert fresh['export_hash'] == actual_hash
        assert all(v['exit_code'] == 0 and v['export_hash'] == actual_hash for v in fresh['kernels'].values())
        assert set(fresh['audit']['axioms']) <= ALLOWED
        rendered = (output / 'formal-statement.txt').read_bytes()
        assert len(rendered) == fresh['audit']['rendered_utf8_bytes']
        assert hashlib.sha256(rendered).hexdigest() == fresh['audit']['proposition_hash']
        if sys.argv[1:] == ['--record']:
            (HERE / 'record.json').write_text(json.dumps(fresh, sort_keys=True, indent=2) + '\n')
            (HERE / 'formal-statement.txt').write_bytes(rendered)
        else:
            assert not sys.argv[1:], 'unexpected argument'
            assert fresh == json.loads((HERE / 'record.json').read_text()), 'record differs from fresh replay'
            assert rendered == (HERE / 'formal-statement.txt').read_bytes(), 'rendered statement differs'
        print('Profiles16: typed probe, record, rendering, six kernels and axiom closure verified', flush=True)

if __name__ == '__main__':
    try:
        main()
    except (AssertionError, OSError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
        print(f'Profiles16 check failed: {exc}', file=sys.stderr)
        sys.exit(1)
