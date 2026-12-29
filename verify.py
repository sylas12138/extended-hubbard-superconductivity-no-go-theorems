#!/usr/bin/env python3
"""Build the public zero-temperature sources, re-query the public targets and replay each compiled module."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
os.environ.setdefault('LEAN_NUM_THREADS', '2')
out = ROOT / '.scratch' / 'verification'
out.mkdir(parents=True, exist_ok=True)


def require(ok, description):
    if not ok:
        raise SystemExit(description)


def run(label, args, stdin=None):
    path = out / (label + '.txt')
    with path.open('w', encoding='utf-8') as f:
        child = sp.run(args, input=stdin, text=True, stdout=f, stderr=sp.STDOUT)
    result = path.read_text(encoding='utf-8')
    if child.returncode:
        print(result[-3000:], file=sys.stderr)
        raise SystemExit(f'{label} failed, see {path.relative_to(ROOT)}')
    return result


require(sys.argv[1:] in ([], ['--snapshot']), 'usage: python3 verify.py [--snapshot]')
sources = sorted(Path('NoGo').rglob('*.lean')) + [Path('NoGo.lean')]
if '--snapshot' in sys.argv:
    pinned = {}
    for line in Path('evidence/SHA256SUMS').read_text().splitlines():
        h, name = line.split('  ', 1)
        pinned[name] = h
        require(hashlib.sha256(Path(name).read_bytes()).hexdigest() == h, f'changed file {name}')
    require({str(p) for p in sources} == {n for n in pinned if n.endswith('.lean')},
            'snapshot source inventory differs')
mods = {'.'.join(p.with_suffix('').parts) for p in sources}
ts = re.findall(r'^#print axioms (\S+)', Path('NoGo.lean').read_text(), re.M)
require(ts and len(ts) == len(set(ts)), 'empty or duplicate targets')
print(f'Building {len(mods)} local modules', flush=True)
built = run('build', ['lake', 'build', 'NoGo'])
require(not re.search(r'uses .sorry.|sorryAx', built), 'proof placeholder reported')
cmd = 'import NoGo\n' + ''.join(f'#check @{t}\n#print axioms {t}\n' for t in ts)
report = run('targets', ['lake', 'env', 'lean', '--stdin'], cmd)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for t in ts:
    m = re.search("'" + re.escape(t) + r"' depends on axioms:\s*\[([^\]]*)\]", report)
    require(m is not None and set(re.split(r',\s*', m[1])) <= allowed, 'check axioms of ' + t)
print(f'Checked {len(ts)} targets, replaying project with leanchecker', flush=True)
replay = run('replay', ['lake', 'env', 'leanchecker', '-v', 'NoGo'])
seen = re.findall(r'^replaying (\S+)', replay, re.M)
require(len(seen) == len(mods) and set(seen) == mods,
        'replay inventory differs, inspect .scratch/verification/replay.txt')
result = {'lean': run('version', ['lake', 'env', 'lean', '--version']).strip(),
          'modules': len(mods), 'targets': len(ts), 'leanchecker_exit': 0,
          'same_modules': True, 'allowed_axioms': sorted(allowed)}
(out / 'verified.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result))
