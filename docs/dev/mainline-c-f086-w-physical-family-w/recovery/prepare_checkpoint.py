"""Stage C6 only after the actual compile, restore and save receipts exist.

This script does not compile, restore, publish, or create a Library copy.
It validates the completed receipts and prepares the text-only git payload.
"""

from pathlib import Path
import hashlib
import json
import re
import shutil


ROOT = Path(__file__).resolve().parents[1]
WORK = ROOT / 'work6'
DOWNLOAD = WORK / 'downloaded'
OBJECTS = DOWNLOAD / 'objects/round'
STAGE = ROOT / 'commit6'
SOURCE_REL = Path('docs/source-only/20261207-f086-w-physical-family-w')
EVIDENCE_REL = Path('docs/dev/mainline-c-f086-w-physical-family-w')
SOURCE = STAGE / SOURCE_REL
EVIDENCE = STAGE / EVIDENCE_REL
NAME = 'P5OriginalWPhysicalAtomFamilyW'
MODULE = 'ImbalancedChen.' + NAME
NS = 'ImbalancedChen.P5Z.OriginalWPhysicalAtomFamilyW.'
DECLARATION = NS + 'actual_outerSigma_fixed_rank_mesh_W'
BASE = '6ca67fed3af116a1303fc97b8ebfae52f33139e3'
SOURCE_SHA256 = '6f4834baab1fd60f091f48cb192766c4a9a038f05daa88031209e6fd0ef5bd5a'
ARCHIVE_NAME = 'f086-w-physical-family-W-20261207.zip'
GEOMETRY = 'ImbalancedChen.P5OriginalWWholeAtomGeometry'
LOG_PRIME = 'ImbalancedChen.LogPrimeBoxMesh'
EXPECTED_EXISTING_OBJECTS = {
    'ImbalancedChen.P5OriginalWPhysicalAtomFamily':
        'c0eb72132a623f793f39692e0b9c9914bc15b38c6bf8153b572461a6d25f7ec1',
    'ImbalancedChen.P5OriginalWPhysicalAtomNormalization':
        'a948df9322e4f26756bdd697183f09e0880a432c0428082a6e70fcdf56fa8a2a',
    GEOMETRY: '538a781d608444c7749ffdaf57745e9fbf23474fdcd6da56eec9762add2783da',
    LOG_PRIME: '9e73c5540abaf6fe58d548dd9cbef08ad8d4d1bc4a943bde85a45cbfe8f1153e',
}
REQUIRED_PROOF_TARGETS = {
    'ImbalancedChen.P5Z.OriginalWWholeAtomGeometry.actual_W_halfopen_atom_preconditions',
    'ImbalancedChen.P5Z.OriginalWPhysicalAtomNormalization.actual_outerSigma_fixed_atom_W',
    'ImbalancedChen.P5Z.OriginalWPhysicalAtomFamily.actual_outerSigma_fixed_rank_mesh_decomposition',
}
REVIEW_FILES = [
    'scope-and-reuse-plan.md', 'semantic-review.md',
    'geometry-current-kernel.json', 'release-channel-check.json',
    'consumer-edge-check.json', 'prerequisites.json',
]
ROUND_RECEIPTS = [
    'final-compile-receipts.json', 'compile-attempts.json', 'kernel-receipt.json',
    'audit-receipt.json', 'resolution-receipt.json',
    'resolved-source-object-manifest.json', 'lean-path.txt',
]
CACHE_RECEIPTS = [
    'restore-acceptance.json', 'cache-gates.json', 'lean-cache.json',
    'cache-restore-config.json', 'cache-backup-report.json',
    'cache-inspect-report.json', 'cache-restore-report.json', 'cache-verify-report.json',
]
LOG_FILES = [
    'compile1.log', 'compile2.log', NAME + '.kernel.log',
    'P5OriginalWWholeAtomGeometry.current-kernel.log',
]


def read(path):
    return json.loads(path.read_text())


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')


def copy(src, dst):
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dst)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def main():
    # No PASS checkpoint or stage writes before the real evidence is available.
    source = WORK / 'src/ImbalancedChen' / (NAME + '.lean')
    archive = ROOT / 'delivery' / ARCHIVE_NAME
    donor_dir = OBJECTS / 'evidence/geometry-donor'
    inputs = [
        source, archive, WORK / 'README-draft.md',
        WORK / 'archive-metadata.json', WORK / 'archive-save-receipt.json',
        WORK / 'restore-task.json', DOWNLOAD / 'cache-bundle/manifest.json',
        OBJECTS / 'src/ImbalancedChen' / source.name,
        OBJECTS / 'src/AuditWPhysicalFamilyW.lean',
        OBJECTS / 'src/ResolveWPhysicalFamilyWImports.lean',
        OBJECTS / 'direct-dependency-edges.json', OBJECTS / 'logs/audit.log',
        donor_dir / 'resolver-binding.json', donor_dir / 'geometry-accepted-checkpoint.json',
        donor_dir / 'P5OriginalWWholeAtomGeometry.accepted.lean',
    ]
    inputs += [OBJECTS / name for name in ROUND_RECEIPTS]
    inputs += [DOWNLOAD / name for name in CACHE_RECEIPTS]
    inputs += [OBJECTS / 'evidence' / name for name in REVIEW_FILES]
    inputs += [OBJECTS / 'logs' / name for name in LOG_FILES]
    inputs += [OBJECTS / 'lib/ImbalancedChen' / (NAME + '.' + ext)
               for ext in ['olean', 'ilean']]
    missing = [str(path) for path in inputs if not path.is_file()]
    assert not missing, 'Required completed artifacts are missing: ' + ', '.join(missing)

    compiled = read(OBJECTS / 'final-compile-receipts.json')
    assert len(compiled) == 1 and compiled[0]['exit'] == 0
    assert compiled[0]['module'] in {NAME, MODULE}
    assert '-DwarningAsError=true' in compiled[0]['command']
    assert source.read_bytes() == (OBJECTS / 'src/ImbalancedChen' / source.name).read_bytes()
    assert sha(source) == SOURCE_SHA256 == compiled[0]['source_sha256']
    for ext in ['olean', 'ilean']:
        assert sha(OBJECTS / 'lib/ImbalancedChen' / (NAME + '.' + ext)) == compiled[0][ext + '_sha256']
    assert sha(OBJECTS / 'logs/compile2.log') == compiled[0]['log_sha256']
    source_text = source.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', source_text)
    assert re.findall(r'^theorem (\w+)', source_text, re.M) == ['actual_outerSigma_fixed_rank_mesh_W']
    assert not re.findall(r'^private theorem ', source_text, re.M)
    assert not re.findall(r'^(?:private )?def ', source_text, re.M)
    direct_imports = re.findall(r'^import (\S+)', source_text, re.M)
    assert direct_imports == [
        'ImbalancedChen.P5OriginalWPhysicalAtomFamily', GEOMETRY,
    ]

    audit = read(OBJECTS / 'audit-receipt.json')
    assert audit['exit'] == 0 and len(audit['axiom_reports']) == 1
    assert audit['axiom_reports'][0]['declaration'] == DECLARATION
    raw_log = OBJECTS / 'logs/audit.log'
    assert sha(raw_log) == audit['log_sha256']
    reports = re.findall(r"'([^']+)' depends on axioms: \[([\s\S]*?)\]", raw_log.read_text())
    assert len(reports) == 1 and reports[0][0] == DECLARATION
    expected_axioms = {'propext', 'Classical.choice', 'Quot.sound'}
    assert set(audit['axiom_reports'][0]['axioms']) == expected_axioms
    for _, body in reports:
        assert {v.strip().split('.{', 1)[0] for v in body.split(',')} == expected_axioms
    edges = read(OBJECTS / 'direct-dependency-edges.json')
    graph = {}
    for edge in edges:
        marker, kind, src, target = edge.split('|')
        assert marker == 'DIRECT_EDGE' and kind in ['type', 'value']
        graph.setdefault(src, {'type': [], 'value': []})[kind].append(target)
    for row in graph.values():
        for kind in row:
            row[kind] = sorted(set(row[kind]))
    assert set(graph) == {DECLARATION}
    assert REQUIRED_PROOF_TARGETS <= set(graph[DECLARATION]['value'])
    required = read(OBJECTS / 'evidence/consumer-edge-check.json')
    assert required['status'] == 'PASS'
    for item in required['required_edges']:
        assert item['target'] in graph[item['source']][item['kind']]
    required_value_targets = {item['target'] for item in required['required_edges']
                              if item['source'] == DECLARATION and item['kind'] == 'value'}
    assert REQUIRED_PROOF_TARGETS <= required_value_targets

    objects = read(OBJECTS / 'resolved-source-object-manifest.json')
    by_module = {row['module']: row for row in objects}
    assert len(objects) == len(by_module) == 5
    assert set(by_module) == {MODULE, *EXPECTED_EXISTING_OBJECTS}
    assert sum(not row['reused'] for row in objects) == 1
    assert not by_module[MODULE]['reused']
    assert sum(row['recompiled_existing'] for row in objects) == 0
    assert all(row['current_resolver_hash_matched'] for row in objects)
    assert by_module[MODULE]['object_sha256'] == compiled[0]['olean_sha256']
    assert by_module[MODULE]['source_sha256'] == SOURCE_SHA256
    assert by_module[MODULE]['source_git_blob'] == git_blob(source)
    for module, expected in EXPECTED_EXISTING_OBJECTS.items():
        assert by_module[module]['reused'] and by_module[module]['object_sha256'] == expected

    binding = read(donor_dir / 'resolver-binding.json')
    assert binding['module'] == GEOMETRY
    assert binding['source_sha256'] == 'eb7c92ec444a9dbfae5074cbc0f6155c59cd97fe6ae55d56c9279492e0dc62cb'
    assert binding['source_git_blob'] == '182755402c53c100fe6f74c0d4177f6496dd2f3e'
    assert binding['object_sha256'] == EXPECTED_EXISTING_OBJECTS[GEOMETRY]
    assert sha(donor_dir / 'P5OriginalWWholeAtomGeometry.accepted.lean') == binding['source_sha256']
    assert git_blob(donor_dir / 'P5OriginalWWholeAtomGeometry.accepted.lean') == binding['source_git_blob']
    geometry = read(OBJECTS / 'evidence/geometry-current-kernel.json')
    assert geometry['exit'] == 0
    assert geometry['object_sha256'] == EXPECTED_EXISTING_OBJECTS[GEOMETRY]
    assert geometry['LogPrimeBoxMesh_object_sha256'] == EXPECTED_EXISTING_OBJECTS[LOG_PRIME]
    assert sha(OBJECTS / 'logs/P5OriginalWWholeAtomGeometry.current-kernel.log') == geometry['log_sha256']
    kernel = read(OBJECTS / 'kernel-receipt.json')
    assert len(kernel) == 1 and kernel[0]['exit'] == 0
    assert kernel[0]['module'] == MODULE
    assert kernel[0]['olean_sha256'] == compiled[0]['olean_sha256']
    assert sha(OBJECTS / 'logs' / (NAME + '.kernel.log')) == kernel[0]['log_sha256']

    manifest_path = DOWNLOAD / 'cache-bundle/manifest.json'
    manifest = read(manifest_path)
    restore = read(DOWNLOAD / 'restore-acceptance.json')
    assert restore['status'] == 'PASS' and restore['import_exit'] == restore['kernel_exit'] == 0
    assert restore['audit_output_byte_identical']
    assert restore['requires_prior_donor_objects'] and not restore['all_imports_rebuilt']
    restored_objects = restore['restored_resolved_objects']
    assert len(restored_objects) == 5 and {row['module'] for row in restored_objects} == set(by_module)
    assert sum(row['restored_from_archive'] for row in restored_objects) == 1
    for row in restored_objects:
        assert row['sha256'] == by_module[row['module']]['object_sha256']
        assert row['restored_from_archive'] == (row['module'] == MODULE)
    for ext in ['olean', 'ilean']:
        entries = [entry for entry in manifest['entries'] if entry['path'].endswith('.' + ext)]
        assert len(entries) == 1
        assert entries[0]['path'] == 'round/lib/ImbalancedChen/' + NAME + '.' + ext
        assert entries[0]['sha256'] == compiled[0][ext + '_sha256']
    metadata = read(WORK / 'archive-metadata.json')
    assert Path(metadata['file']).name == ARCHIVE_NAME
    assert sha(archive) == metadata['sha256'] and archive.stat().st_size == metadata['bytes']
    assert sha(manifest_path) == metadata['manifest_sha256'] == restore['manifest_sha256']
    assert metadata['archived_files'] == len(manifest['entries'])
    for receipt in [metadata, restore]:
        assert receipt['new_olean_modules'] == 1
        assert receipt['refreshed_existing_olean_modules'] == 0
        assert receipt['archived_olean_modules'] == 1
    saved = read(WORK / 'archive-save-receipt.json')
    assert saved['status'] == 'succeeded' and saved['library_file_id']
    assert saved['file_name'] == ARCHIVE_NAME and saved['file_size_bytes'] == metadata['bytes']
    restore_task = read(WORK / 'restore-task.json')['task_id']
    assert restore_task
    readme = (WORK / 'README-draft.md').read_text()
    assert 'actual_outerSigma_fixed_rank_mesh_W' in readme and BASE in readme

    # Same staging and hash payload format as C5, with only named review evidence.
    copy(source, SOURCE / 'src/ImbalancedChen' / source.name)
    for name in ['AuditWPhysicalFamilyW.lean', 'ResolveWPhysicalFamilyWImports.lean']:
        copy(OBJECTS / 'src' / name, SOURCE / 'src' / name)
    for name in ROUND_RECEIPTS:
        copy(OBJECTS / name, EVIDENCE / name)
    for name in CACHE_RECEIPTS:
        copy(DOWNLOAD / name, EVIDENCE / name)
    copy(manifest_path, EVIDENCE / 'cache-manifest.json')
    for name in REVIEW_FILES:
        copy(OBJECTS / 'evidence' / name, EVIDENCE / 'review' / name)
    for path in sorted(donor_dir.rglob('*')):
        if path.is_file() and path.suffix in {'.json', '.md', '.log', '.txt', '.diff', '.lean'}:
            copy(path, EVIDENCE / 'review/geometry-donor' / path.relative_to(donor_dir))
    for name in LOG_FILES:
        copy(OBJECTS / 'logs' / name, EVIDENCE / 'logs' / name)
    (EVIDENCE / 'axioms.txt').write_text('\n\n'.join(
        "'" + decl + "' depends on axioms: [" + body + ']' for decl, body in reports) + '\n')
    write(EVIDENCE / 'direct-dependency-graph.json', {
        'scope': 'Immediate checked type and proof-value constant edges; not a production transitive DAG.',
        'raw_edge_count': len(edges), 'raw_log_sha256': sha(raw_log),
        'raw_edge_file_sha256': sha(OBJECTS / 'direct-dependency-edges.json'), 'declarations': graph,
    })
    proof_edges = [{'source': DECLARATION, 'kind': 'value', 'target': target}
                   for target in sorted(REQUIRED_PROOF_TARGETS)]
    checkpoint = {
        'status': 'ISOLATED_STRICT_AND_KERNEL_PASS_RESTORE_PASS',
        'date': '2026-12-07', 'repository': 'UyNewNas/goldbach-formalization',
        'branch': 'codex/mainline-c-f072-20261201', 'base_commit': BASE,
        'formula_lock': 'short@3d34cbc3cd9982c6664e3666f6edf6299f45a458',
        'manuscript': 'UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa',
        'manuscript_source': 'paper/release-20261106/en/coefficient-appendix.tex',
        'phase': 'S1', 'formula': 'F086', 'classification': 'INTEGRATE_OR_REUSE',
        'scope': 'For one fixed original selected W row and rough rank, consume the original prefix/xi/endpoint conditions and mesh reserve to derive the exact physical outerSigma family W identity and atomwise coefficient bounds.',
        'source_directory': str(SOURCE_REL / 'src'), 'modules': [MODULE],
        'main_declarations': [DECLARATION], 'support_declarations': [],
        'before': [
            'C5 accepted the exact fixed-rank original retained-rough mesh decomposition, but did not consume the C4 W atom identity on its right side.',
            'C4 and Geometry were accepted separately; the original geometry had not yet supplied C4 trace/disjointness uniformly over this fixed-rank family in the physical consumer.',
        ],
        'after': [
            'For every original outerCells member at the fixed rank, Geometry supplies the actual computed Trace and alphabet disjointness required by C4.',
            'The strong Z cutoff is derived locally from the same original xi/width and prefix endpoint reserves, without a new caller premise.',
            'C4 gives the three atomwise coefficient bounds and atom equality; C5 and finite sum_congr yield the literal fixed-rank physical outerSigma W family identity.',
            'Original retainedRoughTest and complete-modulus Squarefree remain in every W summand.',
        ],
        'consumer': {
            'verified': [DECLARATION], 'direct_proof_edges': proof_edges,
            'Geometry_preconditions_consumed_this_round': True,
            'C4_fixed_atom_W_consumed_this_round': True,
            'C5_rank_decomposition_consumed_this_round': True,
            'fixed_rank_actual_W_family_closed': True,
            'required_next_integration': 'Only the original F086 prerequisites actually needed beyond this fixed-rank family: common mesh/rank aggregation, total scalar cost and original family/error conditions remain unproved.',
            'downstream': 'ImbalancedChen.P5OriginalElevenEventualAssembly.eventual_mean_of_joint_suppliers',
            'parameter': 'h₁₀₁₁',
            'terminal': 'ImbalancedChen.P5OriginalElevenEventualAssembly.eventual_D12_of_joint_suppliers',
            'terminal_instantiated_this_round': False,
        },
        'preserved_scope': {
            'same_outerSigma_definition': True,
            'same_fixedRoughSupport_and_ordinaryRetainOdd': True,
            'same_original_outerCells_and_halfopen_finePrimeSet': True,
            'crossing_cells_keep_original_retained_intersection': True,
            'same_selected_row_N_cap_w_Z_L_betaLevel': True,
            'same_prefix_and_small_carriers': True,
            'same_four_smooth_factors': True,
            'same_complete_modulus_squarefree_test': True,
            'same_rank_sign_parity_beta_and_label_factorials': True,
            'rank_zero_not_excluded': True, 'strict_cutoff_inequality_not_added': True,
            'new_caller_Trace_Disjoint_sorting_or_coverage_hypotheses': 0,
            'new_beta_or_coefficient_nonzero_hypotheses': 0,
            'original_existing_definitions_and_statements_edited': 0,
            'new_task_specific_definitions': 0, 'new_private_helpers': 0,
            'new_public_theorems': 1, 'new_axioms_or_placeholders': 0,
            'physical_consumer_premises': 'Original selected W row, hab, adjacent prefix separation, xi/width reserve, prefix endpoint bounds, fixed-rank (r+2)*meshStep <= delta, and 1 <= A <= N^(1/3) remain explicit.',
            'coefficient_bounds': 'For each original atom and integer q, |gamma1 q|, |gamma2 q| and |rho3 q| are at most one; no bound on the exterior scalar or its family norm is claimed.',
            'full_squarefree_test': 'Fret q = if Squarefree q then retainedRoughTest N cap w Z L H q else 0 remains on the complete physical modulus.',
        },
        'strict_compile': {'status': 'PASS', 'new_modules': 1,
                           'task_id': compiled[0]['task_id'], 'receipt': 'final-compile-receipts.json'},
        'kernel': {'status': 'PASS', 'task_id': kernel[0]['task_id'], 'receipt': 'kernel-receipt.json'},
        'audit': {'status': 'PASS', 'task_id': audit['task_id'], 'declarations': 1,
                  'axioms': ['propext', 'Classical.choice', 'Quot.sound'],
                  'direct_type_and_value_edges_recorded': True, 'raw_edge_count': len(edges),
                  'required_type_edges': sum(row['kind'] == 'type' for row in required['required_edges']),
                  'required_value_edges': sum(row['kind'] == 'value' for row in required['required_edges']),
                  'direct_family_W_proof_edges': proof_edges, 'raw_log_sha256': sha(raw_log)},
        'environment': manifest['context'], 'objects': [row for row in objects if not row['reused']],
        'dependency_reuse': {
            'measured_named_existing_modules': 4, 'new_module_direct_imports': direct_imports,
            'existing_modules': [row for row in objects if row['reused']],
            'prior_checkpoint': 'docs/dev/mainline-c-f086-w-physical-family/checkpoint.json@' + BASE,
            'Geometry_binding': 'Historical actual source eb7c92ec.../18275540... and current C5 resolver object 538a781d... match the accepted Geometry receipt. The C source-only copy is byte-identical; no newline was added.',
            'Geometry_current_kernel': {'status': 'PASS', 'task_id': geometry['task_id'],
                                        'receipt': 'review/geometry-current-kernel.json'},
            'LogPrime_binding': 'Reuse the accepted C5 source-bound 9e73c554... object. No LogPrime source/object rebuild or new donor-binding claim is made this round.',
            'old_modules_rebuilt': 0, 'old_mathematical_sources_changed': 0,
            'all_imports_freshly_rebuilt': False,
        },
        'archive': {
            'file': archive.name, 'sha256': metadata['sha256'], 'bytes': metadata['bytes'],
            'manifest_sha256': metadata['manifest_sha256'], 'scope': 'explicit_selected_files',
            'new_proof_olean_modules': 1, 'refreshed_existing_olean_modules': 0,
            'archived_olean_modules': 1, 'archived_files': len(manifest['entries']),
            'actual_objects_included': True, 'tool_commit': 'aa43d92eeedb77234f4ab1a4be7aad9dab27341e',
            'restore_status': 'PASS', 'restore_task_id': restore_task,
            'restored_archive_module_hashes_matched': 1, 'restored_named_inherited_hashes_matched': 4,
            'restored_import_and_axiom_audit_exit': restore['import_exit'],
            'restored_target_kernel_exit': restore['kernel_exit'],
            'audit_output_byte_identical': True, 'requires_prior_donor_objects': True,
            'private_durable_copy_saved': True, 'release_published': restore['release_published'],
            'release_blocker': restore.get('release_blocker'), 'last_usable_compile_copy_preserved': True,
        },
        'new_verified_necessary_main_declarations': 1,
        'new_verified_public_support_declarations': 0,
        'new_original_formula_closure': 0, 'new_phase1_formula_closure': 0,
        'new_phase1_terminal_closure': 0, 'new_certified_finite_coverage': 0,
        'new_fixed_rank_W_family_identity': True, 'fixed_rank_actual_W_family_closed': True,
        'production_transitive_dag_accepted': False,
        'unresolved': [
            'Original all-rank common mesh and finite rank aggregation; total absolute scalar norm.',
            'Global prefix-family and other-policy coverage under the original endpoint conditions.',
            'Original crossing/order/rough-wall error budgets.',
            'Global squarefree removal/collision bounds and the analytic tensor expansion.',
            'Required SW, signed PP and density/fallback inputs on the same actual coefficient.',
            'h₁₀₁₁, the terminal lower estimate and the full original F086/S1 conclusions.',
        ],
        'next': 'Continue only a necessary original F086 ancestor beyond the now verified fixed-rank W family; preserve all original selectors, geometric conditions, signs, beta, factorials and manuscript/external-input boundaries.',
    }
    write(EVIDENCE / 'checkpoint.json', checkpoint)
    copy(WORK / 'README-draft.md', EVIDENCE / 'README.md')
    (SOURCE / 'README.md').write_text('''# F086 fixed-rank original physical W family

Accepted isolated source snapshot within the original mainline-C F086 scope.
One new module and one public theorem, with no new top-level definitions or
private helpers. Geometry supplies the original per-atom C4 prerequisites;
C4 and C5 yield the literal fixed-rank physical outerSigma W family identity
and the three atomwise coefficient bounds. Original conditions and selectors
remain explicit, including the complete-modulus squarefree test.

Strict compilation, axiom audit, independent kernel checking and actual
incremental-object restore passed. One new olean/ilean pair is archived;
all four named existing modules are reused without recompilation.

See ../../dev/mainline-c-f086-w-physical-family-w/README.md and checkpoint.json
for exact consumers, source/object provenance and current Geometry checking.
All-rank common mesh, total scalar norm, global prefix coverage, wall budgets,
global squarefree removal and SW/PP/density/h1011 remain open. No production
transitive rebuild, complete F086 closure or S1 terminal closure is claimed.
''')
    files = []
    for path in sorted(STAGE.rglob('*')):
        if path.is_file():
            data = path.read_bytes()
            files.append({'path': path.relative_to(STAGE).as_posix(), 'mode': '100644', 'type': 'blob',
                          'content': data.decode(),
                          'expected_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()})
    write(WORK / 'commit-files.json', files)
    print(json.dumps({'files': len(files), 'bytes': sum(len(row['content'].encode()) for row in files),
                      'public_declarations': len(graph), 'main_declarations': 1,
                      'direct_edges': len(edges), 'required_edges': len(required['required_edges']),
                      'named_objects': len(objects), 'old_modules_rebuilt': 0,
                      'new_formula_closures': 0, 'new_terminal_closures': 0}, indent=2))


if __name__ == '__main__':
    main()
