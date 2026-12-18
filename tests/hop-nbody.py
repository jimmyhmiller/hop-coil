#!/usr/bin/env python3
"""Compare every field after different step counts, before energy rounding."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--compiler', choices=('hop-coil', 'hop-fast', 'coil-js'), default='hop-coil')
compiler = parser.parse_args().compiler
trace, promotion = {
    'hop-coil': ('HOP_COIL_TRACE', 'numeric loop:'),
    'hop-fast': ('HOP_FAST_TRACE', 'hop-fast packed-loop'),
    'coil-js': (None, None),
}[compiler]
root = Path(__file__).resolve().parents[1]
driver = Path(os.environ.get('COIL_JS', root.parent/'coil-js')) if compiler == 'coil-js' else root
source = (root / 'out/js/jsbench/shootout/n-body.js').read_text()
prefix, sep, _ = source.rpartition('const N =')
result = 'return(energy( bodies).toFixed(9));'
if not sep or prefix.count(result) != 1:
    raise RuntimeError('Unrecognized upstream N-body source')
steps = [0, 1, 17, 1000]
with tempfile.TemporaryDirectory() as tmp:
    js = Path(tmp) / 'state.js'
    exe = Path(tmp) / 'state'
    js.write_text(prefix.replace(result, 'return JSON.stringify(bodies);') +
                  ''.join(f'\nconsole.log(run({n}));' for n in steps))
    build = subprocess.run([driver / compiler, js, '-o', exe], text=True,
                           env={**os.environ, trace: '1'} if trace else None, capture_output=True)
    if build.returncode or (promotion and promotion not in build.stderr):
        raise RuntimeError(build.stderr or f'Missing optimization trace {promotion}')
    node = subprocess.check_output(['node', js], text=True)
    js.unlink()
    native = subprocess.check_output([exe, '-'], text=True)
    for n, expected, actual in zip(steps, node.splitlines(), native.splitlines(), strict=True):
        if json.loads(expected) != json.loads(actual):
            raise RuntimeError(f'Simulation states differ after {n} steps')
        print(f'{compiler} matches Node after {n} steps')
