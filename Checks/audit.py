#!/usr/bin/env python3
"""Check the archived replay transcripts against every shipped Lean source.
This is a transcript audit. Run replay.py for an independent kernel replay.
"""
from collections import Counter
from pathlib import Path
import hashlib
import re
from replay import declarations

root = Path(__file__).resolve().parents[1]
sources = {p.stem:p for p in (root / 'Lean').glob('*.lean')}
seen = Counter()

def require(condition, detail):
    if not condition:
        raise SystemExit('Audit failed for ' + detail)

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

require(len(sources) == 89, 'project module count')
for name in ('sources','unified'):
    log = (root / 'Checks' / ('replay-'+name+'.log')).read_text('utf-8')
    require('Lean (version 4.37.1,' in log and '6be762c4573d467cf3159beda61a8e74cc269a36' in log and
            '58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf' in log, name+' toolchain')
    require('warning:' not in log and 'error:' not in log, name+' diagnostics')
    digests = dict(re.findall(r'^build (\w+)  SHA256 ([0-9a-f]{64})$', log, re.M))
    for key, digest in digests.items():
        require(key in sources and sha(sources[key]) == digest, name+' digest of '+key)
    targets = re.findall(r'^replaying (\w+)$', log, re.M)
    require(set(targets) <= digests.keys(), name+' build before replay')
    if name == 'sources':
        require(set(targets) == set(sources)-{'Unified'} == set(digests), name+' coverage')
    else:
        require(targets == ['Unified'] and set(digests) == set(sources), name+' coverage')
    seen.update(targets)
    names = {n for m in digests for n in declarations(sources[m].read_text('utf-8'))}
    reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
    require(len(reports) == len(names) and {n for n,_ in reports} == names, name+' declarations')
    used = {a.strip() for _, aa in reports for a in aa.split(',') if a.strip()}
    require(used <= {'propext', 'Classical.choice', 'Quot.sound'}, name+' axioms')
    require(log.strip().endswith(f'PASS | {len(targets)} project modules replayed over imports | {len(names)} public theorems audited'), name+' pass line')
    print(name, len(digests), 'source digests,', len(targets), 'targets,', len(names), 'declarations')
require(seen == Counter(sources.keys()), 'exactly one replay of each source')
require(digests.keys() == sources.keys(), 'complete last build')
endpoints = {'PC6472.Physics.periodic_selection','PC6472.Multi.marked_probability',
             'PC6472.Unified.blind_iff', 'PC6472.main', 'PC6472.selected_exits',
             'PC6472.Tails.counterexample','PC6472.Physics.available'}
require(len(names)==758 and endpoints <= names, 'final theorems')
for f, last in [('circle','PASS | 44 exact checks'), ('multi','PASS | 23 exact identities | 39 scalar components')]:
    require((root/'Checks'/(f+'.log')).read_text().strip().endswith(last), f+' symbolic check record')
print('Axioms used by public theorems:', ', '.join(sorted(used)))
print('PASS | 89 project modules | 758 public theorem declarations | all transcript digests match')
