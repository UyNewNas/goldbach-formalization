"""Complete the existing accepted object's printer audit, without recompilation.

Original source, objects, audit driver/log and all replay receipts are preserved.
Only the pretty printer's expression budget changes in a distinct audit driver.
The external task ID is attached after the actual tool task has succeeded.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

ROOT = Path('/workspace/c-f086-w-dyadic-numeric-20261208-v2')
NAME = 'P5OriginalWDyadicNumericGates'
FULL = 'AuditWDyadicNumericGatesFullPrint.lean'
OLD = 'AuditWDyadicNumericGates.lean'
SOURCE_TASK = '2401ec7346d84c60a8fa92c8c61f8320'
EXPECTED = {
    'source_sha256': 'b4ec10fe336d0b100a09d393d781d15c2dd0899b7849e09a13cdc7ca67e02b52',
    'olean_sha256': 'ca14e5d47e024119d74bd2168ec2528fdcdb1fc31a0ce781ee6c49a19aba1269',
    'ilean_sha256': '8b5dae102c870bd3d2f931a1d7a502b808b841fde5167fe5d885e251d9028d73',
}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def write(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + '\n')

result = json.loads((ROOT / 'replay-result.json').read_text())
assert result['status'] == 'COMPILED_AUDITED_KERNEL_PASS_ARCHIVE_PENDING'
paths = {
    'source_sha256': ROOT / 'src/ImbalancedChen' / (NAME + '.lean'),
    'olean_sha256': ROOT / 'lib/ImbalancedChen' / (NAME + '.olean'),
    'ilean_sha256': ROOT / 'lib/ImbalancedChen' / (NAME + '.ilean'),
}
before = {key: sha(path) for key, path in paths.items()}
assert before == EXPECTED
assert all(result[key] == digest for key, digest in EXPECTED.items())
original_driver = ROOT / 'src' / OLD
full_driver = ROOT / 'src' / FULL
assert sha(original_driver) == '62350a207c2c235c0e36980519e80bb867b15bce751187fb84583e6a06312b61'
assert full_driver.read_text() == original_driver.read_text().replace(
    'set_option pp.universes true\n',
    'set_option pp.universes true\nset_option pp.maxSteps 1000000\n', 1)
original_log = ROOT / 'logs/audit.log'
assert sha(original_log) == 'c2291c6bd7ea16dd76e7d90fd72e24e4fa5b16d6db88663b45a49a8fb25f1d8c'
assert original_log.read_text().count('⋯') == 59
frozen = ROOT / 'evidence/audit-harness/attempt-0'
assert not frozen.exists()
frozen.mkdir(parents=True)
original_files = ['src/' + OLD, 'logs/audit.log', 'replay-receipts.json',
                  'replay-result.json', 'first-acceptance.json', 'direct-dependency-edges.json']
identity = []
for relative in original_files:
    source = ROOT / relative
    destination = frozen / source.name
    shutil.copyfile(source, destination)
    assert sha(source) == sha(destination)
    identity.append({'original_path': relative, 'frozen_path': str(destination.relative_to(ROOT)),
                     'sha256': sha(source), 'bytes': source.stat().st_size})
write(frozen / 'preserved-original-files.json', {
    'status': 'PRINT_TRUNCATED_REJECTED_BY_BINDER', 'source_task_id': SOURCE_TASK,
    'printer_elisions': 59, 'files': identity,
})
log = ROOT / 'logs/audit-complete.log'
assert not log.exists()
command = ['/opt/lean/bin/lean', '-DwarningAsError=true', FULL]
env = {**os.environ, 'LEAN_PATH': (ROOT / 'lean-path.txt').read_text().strip()}
start = time.time()
completed = subprocess.run(command, cwd=ROOT / 'src', env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
log.write_text(completed.stdout)
receipt = {'gate': 'audit', 'command': command, 'exit': completed.returncode,
           'seconds': time.time() - start, 'log_sha256': sha(log)}
assert completed.returncode == 0, completed.stdout[-16000:]
assert not any(token in completed.stdout for token in ['⋯', '…', '...']), 'Full printer output still contains an omission.'
reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([\s\S]*?)\]|does not depend on any axioms)", completed.stdout)
assert [list(row) for row in reports] == result['axioms']
edges = [line for line in completed.stdout.splitlines() if line.startswith('DIRECT_EDGE|')]
assert edges == json.loads((ROOT / 'direct-dependency-edges.json').read_text())
assert len(edges) == result['direct_edges']
after = {key: sha(path) for key, path in paths.items()}
assert before == after == EXPECTED
for row in identity:
    assert sha(ROOT / row['original_path']) == row['sha256']
metadata = {
    'status': 'PASS', 'source_task_id': SOURCE_TASK, 'source_attempt': 2,
    'audit_harness_corrections': 1, 'proof_objects_recompiled': 0,
    'driver_path': 'src/' + FULL, 'driver_sha256': sha(full_driver),
    'original_driver_sha256': sha(original_driver),
    'original_audit_log_sha256': sha(original_log), 'audit_log_path': 'logs/audit-complete.log',
    'audit_log_bytes': log.stat().st_size, 'receipt': receipt, **EXPECTED,
    'original_acceptance_records_preserved': True, 'axioms_match_original': True,
    'direct_edges_match_original': True, 'generated_declarations_match_original': True,
    'new_declarations': len(reports), 'direct_edges': len(edges), 'elision_count': 0,
    'object_hashes_before': before, 'object_hashes_after': after,
    'preserved_files_manifest_sha256': sha(frozen / 'preserved-original-files.json'),
    'printer_change': 'pp.maxSteps 5000 (pinned Lean default) -> 1000000; no mathematical or proof-object change',
}
write(ROOT / 'audit-correction-run.json', metadata)
print(json.dumps(metadata), flush=True)
