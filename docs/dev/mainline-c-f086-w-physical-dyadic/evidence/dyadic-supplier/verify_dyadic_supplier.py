"""Verify the existing half-open dyadic supplier using accepted C12 imports.

This is verification of existing source, not a new formula or analytic proof.
Only this missing object is compiled; previously accepted modules are reused.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

INPUT = Path('/workspace/c-f086-w-dyadic-supplier-input-20261208-v2')
ROOT = Path('/workspace/c-f086-w-dyadic-supplier-20261208-v2')
PREVIOUS = Path('/workspace/c-f086-w-physical-coprime-20261208')
PROJECT = Path('/workspace/goldbach-line-c')
NAME = 'P5UniqueHalfOpenDyadicFactors'
MODULE = 'ImbalancedChen.' + NAME
NS = 'ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.'
SOURCE = 'd28a24f92b0704a85313805ac89ab2368b207d9a7fec42f38cd10a531f3b6312'
DECLARATIONS = ['length', 'piece', 'indices', 'piece_one', 'piece_nonzero',
    'half_open', 'upper_boundary_zero', 'piece_support', 'active_index_bound',
    'active_length_le', 'reconstruct', 'piece_unit', 'piece_coprime',
    'length_one_le', 'block_bank_card', 'numeric_downward']

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def write(p, value):
    p.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')

assert not ROOT.exists(), 'Inspect previous verification before choosing another output root.'
assert sha(INPUT / 'src/ImbalancedChen' / (NAME + '.lean')) == SOURCE
assert sha(PROJECT / 'ImbalancedChen' / (NAME + '.lean')) == 'e9cd584e309c1f9e7c1fc44e33a2c1387bf266b11d7402d77049dfb94a1a5fd0'
assert sha(PREVIOUS / 'lib/ImbalancedChen/P5OriginalWPhysicalCoprime.olean') == \
    '5444d70a752a4f369d2830274e2b38e10521c874ccf28d9a15b569b69927167c'
lean, checker = '/opt/lean/bin/lean', '/opt/lean/bin/leanchecker'
version = subprocess.check_output([lean, '--version'], text=True)
assert '4.33.0-rc1' in version and '62eed1db4d67' in version, version
for name, rev in [('mathlib', 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'),
                  ('goldbach', '09b97db5764ade1246bfb77206baa1b124760958')]:
    assert subprocess.check_output(['git', '-C', str(PROJECT / '.lake/packages' / name),
        'rev-parse', 'HEAD'], text=True).strip() == rev
(ROOT / 'lib/ImbalancedChen').mkdir(parents=True)
(ROOT / 'logs').mkdir()
shutil.copytree(INPUT / 'src', ROOT / 'src')
shutil.copyfile(INPUT / 'verify_dyadic_supplier.py', ROOT / 'verify_dyadic_supplier.py')
linked = 0
for old in (PREVIOUS / 'lib/ImbalancedChen').iterdir():
    assert old.name not in {NAME + '.olean', NAME + '.ilean'}, old
    (ROOT / 'lib/ImbalancedChen' / old.name).symlink_to(old.resolve(), target_is_directory=old.is_dir())
    linked += 1
env = {**os.environ, 'LEAN_PATH': str(ROOT / 'lib') + ':' + (PREVIOUS / 'lean-path.txt').read_text().strip()}
(ROOT / 'lean-path.txt').write_text(env['LEAN_PATH'] + '\n')
receipts = []

def run(gate, command):
    started = time.time()
    out = subprocess.run(command, cwd=ROOT / 'src', env=env, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    log = ROOT / 'logs' / (gate + '.log')
    log.write_text(out.stdout)
    row = {'gate': gate, 'command': command, 'exit': out.returncode,
        'seconds': time.time() - started, 'log_sha256': sha(log)}
    receipts.append(row)
    write(ROOT / 'replay-receipts.json', receipts)
    print(json.dumps(row), flush=True)
    if out.returncode:
        print(out.stdout[-16000:], flush=True)
        raise SystemExit(out.returncode)
    return out.stdout

run('compile', [lean, '-DwarningAsError=true', '-o', str(ROOT / 'lib/ImbalancedChen' / (NAME + '.olean')),
    '-i', str(ROOT / 'lib/ImbalancedChen' / (NAME + '.ilean')), 'ImbalancedChen/' + NAME + '.lean'])
audit = run('audit', [lean, '-DwarningAsError=true', 'AuditDyadicSupplier.lean'])
reports = re.findall(r"'([^']+)' depends on axioms: \[([\s\S]*?)\]", audit)
assert {NS + n for n in DECLARATIONS} <= {d for d, _ in reports}, reports
for decl, axioms in reports:
    assert {a.strip().split('.{', 1)[0] for a in axioms.split(',') if a.strip()} <= \
        {'propext', 'Classical.choice', 'Quot.sound'}, decl
edges = [line for line in audit.splitlines() if line.startswith('DIRECT_EDGE|')]
write(ROOT / 'direct-dependency-edges.json', edges)
resolution = run('resolution', [lean, '--deps', 'ResolveDyadicSupplierImports.lean'])
assert str(ROOT / 'lib/ImbalancedChen' / (NAME + '.olean')) in resolution.splitlines()
run('kernel', [checker, '--verbose', MODULE])
result = {'status': 'COMPILED_AUDITED_KERNEL_PASS_ARCHIVE_PENDING', 'module': MODULE,
    'source_sha256': SOURCE, 'olean_sha256': sha(ROOT / 'lib/ImbalancedChen' / (NAME + '.olean')),
    'ilean_sha256': sha(ROOT / 'lib/ImbalancedChen' / (NAME + '.ilean')),
    'classification': 'MINIMAL_EXISTING_PROOF_REPAIR_AND_VERIFICATION', 'source_modified': True,
    'axioms': reports, 'direct_edges': len(edges), 'prior_modules_recompiled': 0,
    'linked_preexisting_dependency_entries': linked, 'source_attempts': 2,
    'original_formula_closures': 0, 'S1_terminal_closures': 0, 'release_published': False}
write(ROOT / 'replay-result.json', result)
print(json.dumps(result), flush=True)
