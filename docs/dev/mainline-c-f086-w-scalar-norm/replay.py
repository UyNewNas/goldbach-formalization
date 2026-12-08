"""Single-module scalar-norm acceptance using the accepted C8 object.

No unchanged project object is recompiled. The existing cache tool is used
separately for accepted-object archive and isolated restoration.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument('--source-dir', required=True, type=Path)
parser.add_argument('--c8-root', type=Path, default=Path('/workspace/c-f086-w-all-rank-mesh-20261208'))
parser.add_argument('--project', type=Path, default=Path('/workspace/goldbach-line-c'))
parser.add_argument('--output-root', type=Path, default=Path('/workspace/c-f086-w-scalar-norm-20261208-v2'))
parser.add_argument('--lean-bin-dir', type=Path, default=Path('/opt/lean/bin'))
args = parser.parse_args()
NAME = 'P5OriginalWScalarNorm'
MODULE = 'ImbalancedChen.' + NAME
NS = 'ImbalancedChen.P5Z.OriginalWScalarNorm.'
required_names = ['exists_actual_outerSigma_all_rank_mesh_W_with_scalar_norm']
source = args.source_dir / 'ImbalancedChen' / (NAME + '.lean')
manifest = json.loads((Path(__file__).with_name('candidate-manifest.json')).read_text())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


assert sha(source) == manifest['source_sha256'], 'Candidate bytes differ from the recorded source.'
lean = args.lean_bin_dir / 'lean'
checker = args.lean_bin_dir / 'leanchecker'
version = subprocess.check_output([str(lean), '--version'], text=True)
assert '4.33.0-rc1' in version and '62eed1db4d67' in version, version
assert checker.is_file(), 'The pinned independent kernel checker is unavailable.'
for name, rev in [('mathlib', 'e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'),
                  ('goldbach', '09b97db5764ade1246bfb77206baa1b124760958')]:
    actual = subprocess.check_output(['git', '-C', str(args.project / '.lake/packages' / name),
                                      'rev-parse', 'HEAD'], text=True).strip()
    assert actual == rev, (name, actual, rev)
c7_source = args.c8_root / 'src/ImbalancedChen/P5OriginalWAllRankMesh.lean'
c7_object = args.c8_root / 'lib/ImbalancedChen/P5OriginalWAllRankMesh.olean'
assert sha(c7_source) == '161f77a612d30a23de54d369cc589d9e37f5be8c4ffc48269ca9c04670169328'
assert sha(c7_object) == '85949530dbe1a6a0f726481a43987ded156a1e1352e5dbaa124bc902e43ce2d8'
inherited_path = (args.c8_root / 'lean-path.txt').read_text().strip()
assert inherited_path.split(':')[0] == str(args.c8_root / 'lib')
root = args.output_root
assert not root.exists(), 'Use a fresh isolated output directory; inspect any previous attempt first.'
(root / 'lib/ImbalancedChen').mkdir(parents=True)
(root / 'logs').mkdir()
shutil.copytree(args.source_dir, root / 'src')
# Lean selects the first ImbalancedChen namespace directory. Reuse the
# unchanged C8 namespace entries there, as the existing C6 restore does.
# Otherwise the fresh output namespace hides C8 despite the later LEAN_PATH.
linked = 0
for dependency in (args.c8_root / 'lib/ImbalancedChen').iterdir():
    target = root / 'lib/ImbalancedChen' / dependency.name
    assert dependency.name not in {NAME + '.olean', NAME + '.ilean'}, dependency
    target.symlink_to(dependency.resolve(), target_is_directory=dependency.is_dir())
    linked += 1
env = {**os.environ, 'LEAN_PATH': str(root / 'lib') + ':' + inherited_path}
(root / 'lean-path.txt').write_text(env['LEAN_PATH'] + '\n')
receipts = []


def run(gate, command):
    started = time.time()
    result = subprocess.run(command, cwd=root / 'src', env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    log = root / 'logs' / (gate + '.log')
    log.write_text(result.stdout)
    row = {'gate': gate, 'command': command, 'exit': result.returncode,
           'seconds': time.time() - started, 'log_sha256': sha(log)}
    receipts.append(row)
    (root / 'replay-receipts.json').write_text(json.dumps(receipts, indent=2) + '\n')
    print(json.dumps(row), flush=True)
    if result.returncode:
        print(result.stdout[-20000:], flush=True)
        raise SystemExit(result.returncode)
    return result.stdout


run('compile', [str(lean), '-DwarningAsError=true', '-o', str(root / 'lib/ImbalancedChen' / (NAME + '.olean')),
                '-i', str(root / 'lib/ImbalancedChen' / (NAME + '.ilean')), 'ImbalancedChen/' + NAME + '.lean'])
audit = run('audit', [str(lean), '-DwarningAsError=true', 'AuditWScalarNorm.lean'])
reports = re.findall(r"'([^']+)' depends on axioms: \[([\s\S]*?)\]", audit)
private_prefix = '_private.ImbalancedChen.P5OriginalWScalarNorm.0.' + NS
expected_declarations = {NS + name for name in required_names} | {
    private_prefix + name for name in manifest['private_helpers']} | {
    private_prefix + 'actual_W_group_lengths_le._proof_1_1'}
assert {decl for decl, _ in reports} == expected_declarations, reports
for decl, body in reports:
    assert {part.strip().split('.{', 1)[0] for part in body.split(',')} <= {
        'propext', 'Classical.choice', 'Quot.sound'}, decl
edges = [line for line in audit.splitlines() if line.startswith('DIRECT_EDGE|')]
for target in ['ImbalancedChen.P5Z.OriginalWAllRankMesh.exists_actual_outerSigma_all_rank_mesh_W',
               'Finset.sum_le_sum', private_prefix + 'actual_W_scalar_abs_le']:
    assert 'DIRECT_EDGE|value|' + NS + required_names[0] + '|' + target in edges, target
for caller, target in [
    ('actual_W_scalar_abs_le', private_prefix + 'actual_W_group_lengths_le'),
    ('actual_W_scalar_abs_le', private_prefix + 'groupBlocks_factorial_le'),
    ('groupBlocks_factorial_le', 'Nat.prod_factorial_dvd_factorial_sum'),
    ('actual_W_group_lengths_le', private_prefix + 'W_complete_occurrence_length'),
    ('W_complete_occurrence_length', private_prefix + 'W_finish_occurrence_length'),
]:
    assert 'DIRECT_EDGE|value|' + private_prefix + caller + '|' + target in edges, (caller, target)
(root / 'direct-dependency-edges.json').write_text(json.dumps(edges, indent=2) + '\n')
resolution = run('resolution', [str(lean), '--deps', 'ResolveWScalarNormImports.lean'])
assert str(root / 'lib/ImbalancedChen' / (NAME + '.olean')) in resolution.splitlines()
run('kernel', [str(checker), '--verbose', MODULE])
report = {'status': 'COMPILED_AUDITED_KERNEL_PASS_ARCHIVE_PENDING', 'module': MODULE,
          'source_sha256': sha(root / 'src/ImbalancedChen' / (NAME + '.lean')),
          'olean_sha256': sha(root / 'lib/ImbalancedChen' / (NAME + '.olean')),
          'ilean_sha256': sha(root / 'lib/ImbalancedChen' / (NAME + '.ilean')),
          'axioms': reports, 'direct_edges': len(edges), 'prior_modules_recompiled': 0,
          'linked_preexisting_dependency_entries': linked,
          'original_formula_closures': 0, 'S1_terminal_closures': 0,
          'archive_restored': False, 'release_published': False}
(root / 'replay-result.json').write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
print(json.dumps(report), flush=True)
