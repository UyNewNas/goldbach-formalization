"""Single-module same-mesh W numeric adapter using unchanged accepted C13 dependencies.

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
parser.add_argument('--c13-root', type=Path, default=Path('/workspace/c-f086-w-physical-dyadic-20261208'))
parser.add_argument('--project', type=Path, default=Path('/workspace/goldbach-line-c'))
parser.add_argument('--output-root', type=Path, default=Path('/workspace/c-f086-w-mesh-numeric-20261208'))
parser.add_argument('--lean-bin-dir', type=Path, default=Path('/opt/lean/bin'))
args = parser.parse_args()
NAME = 'P5OriginalWMeshNumericGates'
MODULE = 'ImbalancedChen.' + NAME
NS = 'ImbalancedChen.P5Z.OriginalWMeshNumericGates.'
required_names = ['exists_actual_outerSigma_all_rank_mesh_W_with_numeric_gates']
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
c7_source = args.c13_root / 'src/ImbalancedChen/P5OriginalWPhysicalDyadic.lean'
c7_object = args.c13_root / 'lib/ImbalancedChen/P5OriginalWPhysicalDyadic.olean'
assert sha(c7_source) == '29a09c8282bdf251fbfc35ffdbf61689f01d47f1c87ca81fca91756011f89b19'
assert sha(c7_object) == 'c5f23d44023dfb4d623610d84df37e9b480a1845f941ae3ec6ea61ea4446d515'
inherited_path = (args.c13_root / 'lean-path.txt').read_text().strip()
assert inherited_path.split(':')[0] == str(args.c13_root / 'lib')
root = args.output_root
assert not root.exists(), 'Use a fresh isolated output directory; inspect any previous attempt first.'
(root / 'lib/ImbalancedChen').mkdir(parents=True)
(root / 'logs').mkdir()
shutil.copytree(args.source_dir, root / 'src')
# Lean selects the first ImbalancedChen namespace directory. Reuse the
# unchanged C13 namespace entries there, as the existing C6 restore does.
# Otherwise the fresh output namespace hides inherited modules despite the later LEAN_PATH.
linked = 0
for dependency in (args.c13_root / 'lib/ImbalancedChen').iterdir():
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
audit = run('audit', [str(lean), '-DwarningAsError=true', 'AuditWMeshNumericGates.lean'])
reports = re.findall(r"'([^']+)' depends on axioms: \[([\s\S]*?)\]", audit)
private_prefix = '_private.ImbalancedChen.P5OriginalWMeshNumericGates.0.' + NS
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
for target in [
    private_prefix + 'actual_W_outer_mesh_numeric_geometry',
    'ImbalancedChen.P5Z.OriginalWUniformRankMesh.exists_selected_W_row_uniform_mesh_budget',
    'ImbalancedChen.P5Z.OriginalWUniformRankMesh.selected_W_row_retained_rank_le',
    'ImbalancedChen.P5Z.OriginalWPhysicalAtomFamilyW.actual_outerSigma_fixed_rank_mesh_W',
    '_private.ImbalancedChen.P5OriginalWScalarNorm.0.ImbalancedChen.P5Z.OriginalWScalarNorm.actual_W_scalar_abs_le',
    'ImbalancedChen.P5Z.OriginalWWholeAtomMediumGates.exists_actual_W_whole_box_medium_threshold',
    'ImbalancedChen.P5Z.U1011OriginalFifteenMediumNumericGates.exists_original15_medium_numeric_threshold',
    'Finset.sum_fiberwise_of_maps_to',
]:
    assert 'DIRECT_EDGE|value|' + NS + required_names[0] + '|' + target in edges, target
for target in [
    'ImbalancedChen.P5Z.OriginalPresievedOuterAtomArithmetic.common_parameters_on_selected_cell',
    'ImbalancedChen.P5Z.PresievedRoughGateMeshReserve.roughRegion_dictionary',
]:
    assert 'DIRECT_EDGE|value|' + private_prefix + 'actual_W_outer_mesh_numeric_geometry|' + target in edges, target
for target in [
    'ImbalancedChen.P5Z.U1011OriginalFifteenMediumNumericGates.NumericGates',
    'ImbalancedChen.P5Z.U1011OriginalFifteenMediumNumericGates.innerQuery',
    'ImbalancedChen.P5Z.OriginalWWholeAtomMediumGates.betaEndpointFactors',
    'ImbalancedChen.P5Z.OriginalWActualSmoothWeight.smoothWeight',
    'ImbalancedChen.P5Z.OriginalWRetainedRoughSelector.retainedRoughTest',
]:
    assert 'DIRECT_EDGE|type|' + NS + required_names[0] + '|' + target in edges, target
(root / 'direct-dependency-edges.json').write_text(json.dumps(edges, indent=2) + '\n')
resolution = run('resolution', [str(lean), '--deps', 'ResolveWMeshNumericGatesImports.lean'])
assert str(root / 'lib/ImbalancedChen' / (NAME + '.olean')) in resolution.splitlines()
run('kernel', [str(checker), '--verbose', MODULE])
report = {'status': 'COMPILED_AUDITED_KERNEL_PASS_ARCHIVE_PENDING', 'module': MODULE,
          'source_sha256': sha(root / 'src/ImbalancedChen' / (NAME + '.lean')),
          'olean_sha256': sha(root / 'lib/ImbalancedChen' / (NAME + '.olean')),
          'ilean_sha256': sha(root / 'lib/ImbalancedChen' / (NAME + '.ilean')),
          'axioms': reports, 'generated_internal_declarations': sorted(generated), 'direct_edges': len(edges), 'prior_modules_recompiled': 0,
          'linked_preexisting_dependency_entries': linked,
          'original_formula_closures': 0, 'S1_terminal_closures': 0,
          'source_attempts': manifest['source_attempt'], 'necessary_ancestor_closures': 1,
          'new_finite_coverage': 0, 'archive_restored': False, 'release_published': False}
(root / 'replay-result.json').write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
print(json.dumps(report), flush=True)
