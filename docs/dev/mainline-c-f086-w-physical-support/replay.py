"""Single-module actual W support acceptance using the accepted C10 object.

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
parser.add_argument('--c10-root', type=Path, default=Path('/workspace/c-f086-w-scalar-norm-20261208-v2'))
parser.add_argument('--project', type=Path, default=Path('/workspace/goldbach-line-c'))
parser.add_argument('--output-root', type=Path, default=Path('/workspace/c-f086-w-physical-support-20261208-v2'))
parser.add_argument('--lean-bin-dir', type=Path, default=Path('/opt/lean/bin'))
args = parser.parse_args()
NAME = 'P5OriginalWPhysicalSupport'
MODULE = 'ImbalancedChen.' + NAME
NS = 'ImbalancedChen.P5Z.OriginalWPhysicalSupport.'
required_names = ['actual_W_atom_coefficient_support']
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
c7_source = args.c10_root / 'src/ImbalancedChen/P5OriginalWScalarNorm.lean'
c7_object = args.c10_root / 'lib/ImbalancedChen/P5OriginalWScalarNorm.olean'
assert sha(c7_source) == '8e3349d9e6ddd5d0cfeac4ee495465b36fa38b74ed5ab4a34711c06334229434'
assert sha(c7_object) == '2d854ed3ce5793c81b51724fcc9140bb0783348883ede63e633180133a06023e'
inherited_path = (args.c10_root / 'lean-path.txt').read_text().strip()
assert inherited_path.split(':')[0] == str(args.c10_root / 'lib')
root = args.output_root
assert not root.exists(), 'Use a fresh isolated output directory; inspect any previous attempt first.'
(root / 'lib/ImbalancedChen').mkdir(parents=True)
(root / 'logs').mkdir()
shutil.copytree(args.source_dir, root / 'src')
# Lean selects the first ImbalancedChen namespace directory. Reuse the
# unchanged C8 namespace entries there, as the existing C6 restore does.
# Otherwise the fresh output namespace hides C8 despite the later LEAN_PATH.
linked = 0
for dependency in (args.c10_root / 'lib/ImbalancedChen').iterdir():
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
        print(result.stdout[-16000:], flush=True)
        raise SystemExit(result.returncode)
    return result.stdout


run('compile', [str(lean), '-DwarningAsError=true', '-o', str(root / 'lib/ImbalancedChen' / (NAME + '.olean')),
                '-i', str(root / 'lib/ImbalancedChen' / (NAME + '.ilean')), 'ImbalancedChen/' + NAME + '.lean'])
audit = run('audit', [str(lean), '-DwarningAsError=true', 'AuditWPhysicalSupport.lean'])
reports = re.findall(r"'([^']+)' depends on axioms: \[([\s\S]*?)\]", audit)
private_prefix = '_private.ImbalancedChen.P5OriginalWPhysicalSupport.0.' + NS
expected_declarations = {NS + name for name in required_names} | {
    private_prefix + name for name in manifest['private_helpers']}
audited_declarations = {decl for decl, _ in reports}
assert expected_declarations <= audited_declarations, reports
generated = audited_declarations - expected_declarations
assert all(name.startswith(private_prefix) and '._proof_' in name for name in generated), generated
for decl, body in reports:
    assert {part.strip().split('.{', 1)[0] for part in body.split(',')} <= {
        'propext', 'Classical.choice', 'Quot.sound'}, decl
edges = [line for line in audit.splitlines() if line.startswith('DIRECT_EDGE|')]
for target in [private_prefix + 'actual_group_gamma_support',
               private_prefix + 'actual_W_rho3_support_of_group_support']:
    assert 'DIRECT_EDGE|value|' + NS + required_names[0] + '|' + target in edges, target
for caller, target in [
    ('actual_group_gamma_support', 'ImbalancedChen.actualPrimeSlotBox_prod_le_upper'),
    ('actual_group_gamma_support', 'List.prod_map_le_prod_map₀'),
    ('actual_W_rho3_support_of_group_support', 'ImbalancedChen.actualSmallRosserPlus_active'),
    ('actual_W_rho3_support_of_group_support', 'ImbalancedChen.actualSmallRosserMinus_active'),
]:
    assert 'DIRECT_EDGE|value|' + private_prefix + caller + '|' + target in edges, (caller, target)
for target in ['ImbalancedChen.P5Z.OriginalWWholeAtomMediumGates.betaEndpointFactors',
               'ImbalancedChen.smallRoughRho',
               'ImbalancedChen.P5Z.OriginalWActualSmoothWeight.smoothWeight']:
    assert 'DIRECT_EDGE|type|' + NS + required_names[0] + '|' + target in edges, target
(root / 'direct-dependency-edges.json').write_text(json.dumps(edges, indent=2) + '\n')
resolution = run('resolution', [str(lean), '--deps', 'ResolveWPhysicalSupportImports.lean'])
assert str(root / 'lib/ImbalancedChen' / (NAME + '.olean')) in resolution.splitlines()
run('kernel', [str(checker), '--verbose', MODULE])
report = {'status': 'COMPILED_AUDITED_KERNEL_PASS_ARCHIVE_PENDING', 'module': MODULE,
          'source_sha256': sha(root / 'src/ImbalancedChen' / (NAME + '.lean')),
          'olean_sha256': sha(root / 'lib/ImbalancedChen' / (NAME + '.olean')),
          'ilean_sha256': sha(root / 'lib/ImbalancedChen' / (NAME + '.ilean')),
          'axioms': reports, 'generated_internal_declarations': sorted(generated), 'direct_edges': len(edges), 'prior_modules_recompiled': 0,
          'linked_preexisting_dependency_entries': linked,
          'original_formula_closures': 0, 'S1_terminal_closures': 0,
          'archive_restored': False, 'release_published': False}
(root / 'replay-result.json').write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
print(json.dumps(report), flush=True)
