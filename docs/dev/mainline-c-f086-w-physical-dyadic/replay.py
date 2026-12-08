"""Single-module exact actual W dyadic reassembly using accepted C12 and dyadic objects.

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
parser.add_argument('--supplier-root', type=Path, default=Path('/workspace/c-f086-w-dyadic-supplier-20261208-v2'))
parser.add_argument('--project', type=Path, default=Path('/workspace/goldbach-line-c'))
parser.add_argument('--output-root', type=Path, default=Path('/workspace/c-f086-w-physical-dyadic-20261208'))
parser.add_argument('--lean-bin-dir', type=Path, default=Path('/opt/lean/bin'))
args = parser.parse_args()
NAME = 'P5OriginalWPhysicalDyadic'
MODULE = 'ImbalancedChen.' + NAME
NS = 'ImbalancedChen.P5Z.OriginalWPhysicalDyadic.'
required_names = ['actual_W_atom_dyadic_reassembly']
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
c7_source = args.supplier_root / 'src/ImbalancedChen/P5UniqueHalfOpenDyadicFactors.lean'
c7_object = args.supplier_root / 'lib/ImbalancedChen/P5UniqueHalfOpenDyadicFactors.olean'
assert sha(c7_source) == 'd28a24f92b0704a85313805ac89ab2368b207d9a7fec42f38cd10a531f3b6312'
assert sha(c7_object) == 'fb67eeb0760f2fe3f2af57f5dfedaac15fa86324f1a1116d54425430612058c7'
inherited_path = (args.supplier_root / 'lean-path.txt').read_text().strip()
assert inherited_path.split(':')[0] == str(args.supplier_root / 'lib')
root = args.output_root
assert not root.exists(), 'Use a fresh isolated output directory; inspect any previous attempt first.'
(root / 'lib/ImbalancedChen').mkdir(parents=True)
(root / 'logs').mkdir()
shutil.copytree(args.source_dir, root / 'src')
for rel in ['ImbalancedChen/P5UniqueHalfOpenDyadicFactors.lean', 'AuditDyadicSupplier.lean', 'ResolveDyadicSupplierImports.lean']:
    shutil.copyfile(args.supplier_root / 'src' / rel, root / 'src' / rel)
assert json.loads((args.supplier_root / 'replay-result.json').read_text())['status'] == 'COMPILED_AUDITED_KERNEL_PASS_ARCHIVE_PENDING'
# Lean selects the first ImbalancedChen namespace directory. Reuse the
# unchanged accepted namespace entries there, as the existing C6 restore does.
# Otherwise the fresh output namespace hides the accepted imports despite the later LEAN_PATH.
linked = 0
for dependency in (args.supplier_root / 'lib/ImbalancedChen').iterdir():
    target = root / 'lib/ImbalancedChen' / dependency.name
    assert dependency.name not in {NAME + '.olean', NAME + '.ilean'}, dependency
    if dependency.name in {'P5UniqueHalfOpenDyadicFactors.olean', 'P5UniqueHalfOpenDyadicFactors.ilean'}:
        shutil.copyfile(dependency.resolve(), target)
    else:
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
audit = run('audit', [str(lean), '-DwarningAsError=true', 'AuditWPhysicalDyadic.lean'])
reports = re.findall(r"'([^']+)' depends on axioms: \[([\s\S]*?)\]", audit)
private_prefix = '_private.ImbalancedChen.P5OriginalWPhysicalDyadic.0.' + NS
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
for target in [private_prefix + 'actual_group_gamma_mem_carrier',
               private_prefix + 'sum_actual_carrier_eq_dyadic']:
    assert 'DIRECT_EDGE|value|' + NS + required_names[0] + '|' + target in edges, target
for caller, target in [
    (private_prefix + 'sum_actual_carrier_eq_dyadic', 'ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.reconstruct'),
    (private_prefix + 'sum_actual_carrier_eq_dyadic', 'ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.piece_support'),
    (NS + required_names[0], 'ImbalancedChen.smallRoughRho_eq_zero_of_not_mem'),
    (NS + required_names[0], 'ImbalancedChen.P5Z.OriginalWPhysicalSupport.actual_W_atom_coefficient_support'),
]:
    assert 'DIRECT_EDGE|value|' + caller + '|' + target in edges, (caller, target)
for target in ['ImbalancedChen.Part3.factorCarrier', 'ImbalancedChen.smallRoughRho',
               'ImbalancedChen.P5Z.UniqueHalfOpenDyadicFactors.piece',
               'ImbalancedChen.P5Z.OriginalWRetainedRoughSelector.retainedRoughTest',
               'ImbalancedChen.P5Z.OriginalWActualSmoothWeight.smoothWeight']:
    assert 'DIRECT_EDGE|type|' + NS + required_names[0] + '|' + target in edges, target
(root / 'direct-dependency-edges.json').write_text(json.dumps(edges, indent=2) + '\n')
resolution = run('resolution', [str(lean), '--deps', 'ResolveWPhysicalDyadicImports.lean'])
assert str(root / 'lib/ImbalancedChen' / (NAME + '.olean')) in resolution.splitlines()
run('kernel', [str(checker), '--verbose', MODULE])
report = {'status': 'COMPILED_AUDITED_KERNEL_PASS_ARCHIVE_PENDING', 'module': MODULE,
          'source_sha256': sha(root / 'src/ImbalancedChen' / (NAME + '.lean')),
          'olean_sha256': sha(root / 'lib/ImbalancedChen' / (NAME + '.olean')),
          'ilean_sha256': sha(root / 'lib/ImbalancedChen' / (NAME + '.ilean')),
          'axioms': reports, 'generated_internal_declarations': sorted(generated), 'direct_edges': len(edges), 'prior_modules_recompiled': 0,
          'linked_preexisting_dependency_entries': linked,
          'original_formula_closures': 0, 'S1_terminal_closures': 0,
          'source_attempts': 1, 'previously_unverified_supplier_compiled': 1,
          'supplier_recompiled_for_actual_adapter': False,
          'archive_restored': False, 'release_published': False}
(root / 'replay-result.json').write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
print(json.dumps(report), flush=True)
