#!/usr/bin/env python3
"""Build and kernel-replay the private Lean modules using an existing Mathlib cache.
Run with Python 3.10+. No network calls, installation, Lake update or dependency build.
Set PC_LEAN_BIN and PC_PACKAGES to use another pre-built copy of the pinned tools.
"""
import argparse
import hashlib
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import platform
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / 'Lean'
BASE = Path.home() / 'ATG-Research-Tools-20261226'
BIN = Path(os.getenv('PC_LEAN_BIN', BASE / 'lean-4.37.1-darwin_aarch64/bin'))
PACKAGES = Path(os.getenv('PC_PACKAGES', BASE / 'sources/realfp/RealFPMathlib/.lake/packages'))
REV = '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf'
ENV = dict(os.environ, LEAN_NUM_THREADS='1', PATH=f"{BIN}{os.pathsep}{os.getenv('PATH','')}")

def call(*cmd):
    r = subprocess.run(cmd, env=ENV, cwd=ROOT, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    if r.stdout:
        print(r.stdout.rstrip(), flush=True)
    r.check_returncode()
    return r.stdout

def declarations(source):
    path = []
    for s in source.splitlines():
        if s.startswith('namespace '):
            path.append(s.split()[1])
        elif s.startswith('end ') and path and s.split()[1] == path[-1]:
            path.pop()
        m = re.match(r'^(?:@\[[^]]+\]\s+)*(?:theorem|lemma)\s+(\S+)', s)
        if m:
            yield '.'.join(path + [m.group(1)])

def run(out, targets):
    print('PC-6472 integrated | clean source build and kernel replay', flush=True)
    print(platform.system(), platform.machine(), flush=True)
    version = call(BIN/'lean', '--version')
    if 'version 4.37.1,' not in version:
        raise SystemExit('Expected Lean 4.37.1.')
    print('Mathlib revision')
    rev = call('git', '-C', PACKAGES/'mathlib', 'rev-parse', 'HEAD').strip()
    if rev != REV:
        raise SystemExit('Mathlib revision does not match.')
    libs = sorted(p for p in PACKAGES.glob('*/.lake/build/lib/lean') if p.is_dir())
    ENV['LEAN_PATH'] = os.pathsep.join(map(str, [out, *libs]))
    sources = {p.stem:p.read_text(encoding='utf-8') for p in sorted(SRC.glob('*.lean'))}
    if not {'PC6472','ManyAC','Boundary','BGV','Exit','Passage'} <= set(sources):
        raise SystemExit('Missing endpoint module.')
    if targets == ['sources']:
        targets = sorted(m for m in sources if m != 'Unified')
    def kernel(mod):
        log = subprocess.run([BIN/'leanchecker','--verbose',mod], cwd=ROOT, env=ENV,
                             capture_output=True, text=True)
        if log.returncode != 0 or 'replaying '+mod not in log.stdout.splitlines():
            raise RuntimeError(f'Replay of {mod} failed\n{log.stdout}\n{log.stderr}')
        return log.stdout.strip()
    pool = ThreadPoolExecutor(max_workers=2)
    replays = []
    names, done = [], []
    def build(mod):
        if mod in done:
            return
        src = sources[mod]
        for dep in re.findall(r'^import (\S+)', src, re.M):
            if dep in sources:
                build(dep)
            elif not dep.startswith('Mathlib.'):
                raise SystemExit(f'Unexpected import {dep}')
        if re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b', src):
            raise SystemExit(f'Review required in {mod}.')
        digest = hashlib.sha256((SRC/(mod+'.lean')).read_bytes()).hexdigest()
        print(f'build {mod}  SHA256 {digest}', flush=True)
        log = call(BIN/'lean', '-j1', '-R', 'Lean', '-o', out/(mod+'.olean'), 'Lean/'+mod+'.lean')
        if 'warning:' in log:
            raise SystemExit(f'Lean warning in {mod}')
        names.extend(declarations(src))
        done.append(mod)
        if not targets or mod in targets:
            replays.append(pool.submit(kernel,mod))
    for m in targets or sources:
        build(m)
    print(f'Compiled {len(done)} modules. Auditing {len(names)} public theorem declarations.', flush=True)
    audit = out/'Dependencies.lean'
    audit.write_text(''.join(f'import {m}\n' for m in done) +
                     ''.join(f'#print axioms {n}\n' for n in names), encoding='utf-8')
    deps = call(BIN/'lean', '-j1', '-R', out, audit)
    safe = {'propext', 'Classical.choice', 'Quot.sound'}
    reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", deps)
    if set(n for n,_ in reports) != set(names):
        raise SystemExit('Incomplete public theorem audit.')
    used = {a.strip() for _,aa in reports for a in aa.split(',') if a.strip()}
    if not used <= safe:
        raise SystemExit(f'Unexpected axiom dependencies: {used-safe}')
    print('Axiom dependencies:', ', '.join(sorted(used)), flush=True)
    for result in replays:
        print(result.result(),flush=True)
    pool.shutdown()
    print(f'PASS | {len(targets or done)} project modules replayed over imports | {len(names)} public theorems audited')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('modules', nargs='*', help='optional module names or sources for the frozen union, default all')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='pc6472-') as d:
        run(Path(d).resolve(), args.modules)
