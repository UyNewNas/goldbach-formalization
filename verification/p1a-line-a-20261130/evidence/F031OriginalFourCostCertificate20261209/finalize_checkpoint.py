"""Audit the newly compiled ORIGINAL certificate bridge and archive its delta.

Uses the already accepted lean_cache.py. Does not rerun old proofs or tables.
"""
from pathlib import Path
import gzip
import hashlib
import json
import os
import re
import subprocess
import tempfile
import time

p = Path(__file__).resolve().parent
sha = lambda b: hashlib.sha256(b).hexdigest()
read = lambda n: json.loads((p / n).read_text())
write = lambda n, v: (p / n).write_text(json.dumps(v, ensure_ascii=False, indent=2) + '\n')
names = ['ImbalancedChen.ActualThirdOriginalFixedpointClippedChord', 'ImbalancedChen.ActualThirdOriginalRoundedNewOperations', 'ImbalancedChen.ActualThirdOriginalPositive256Log', 'ImbalancedChen.P2FirstIntegralSeries', 'ImbalancedChen.P2FirstIntegralPolynomialEnclosure', 'ImbalancedChen.P2OriginalCertificateBudgetAssembly', 'ImbalancedChen.P2OriginalFirstIntegralEndpoint', 'ImbalancedChen.P4AOriginalCertificateBaseCost', 'OriginalCertificateBaseCostAudit']
restore_attempts = read('original-basecost-restore-01_VALIDATION.json')['phases'] + read('original-basecost-restore-02_VALIDATION.json')['phases']
restore_phases = [x for x in restore_attempts if x['exit_code']==0] + read('original-basecost-restore-03_VALIDATION.json')['phases']
consumer_attempts = read('original-basecost-consumer-01_VALIDATION.json')['phases']
consumer_phases = read('original-basecost-consumer-02_VALIDATION.json')['phases']
phases = restore_phases + consumer_phases
new = []
for name in names:
    rel = Path(*name.split('.'))
    src = (p / 'src' / rel).with_suffix('.lean')
    obj = (p / 'lib' / rel).with_suffix('.olean')
    sb, ob = src.read_bytes(), obj.read_bytes()
    assert not obj.is_symlink(), name
    matched = [x for x in phases if x['module'] == name]
    assert len(matched) == 2 and {x['phase'] for x in matched} == {'strict', 'kernel'}
    assert all(x['exit_code'] == 0 and x['source_sha256'] == sha(sb)
               and x['object_sha256'] == sha(ob) for x in matched), name
    new.append(dict(module=name, source_bytes=len(sb), source_sha256=sha(sb),
                    object_bytes=len(ob), object_sha256=sha(ob), ordinary_file=True))
write('NEW_OBJECT_IDENTITIES.json', new)
repair=read('SOURCE_REPAIR.json')
repair['acceptance']='STRICT_KERNEL_ACCEPTED'
write('SOURCE_REPAIR.json',repair)

dag_bytes = (p / 'src/declaration-dag.json').read_bytes()
dag = json.loads(dag_bytes)
nodes = {x['name']: x for x in dag['nodes']}
assert len(nodes) == dag['project_node_count']
assert not [x for x in nodes.values() if x['kind'] == 'axiom']
edges = set(nodes)
for x in nodes.values():
    edges.update(x['type_edges'] + x['value_edges'])
assert not [n for n in edges if any(k in n for k in
           ['sorryAx', 'ofReduceBool', 'trustCompiler', 'native_decide'])]
logs = '\n'.join(x['log'] for x in phases if x['phase'] == 'strict')
axioms = {n: sorted(re.findall(r'[A-Za-z_][A-Za-z0-9_.]*', a))
          for n, a in re.findall(r"'([^']+)' depends on axioms:\s*\[(.*?)\]", logs, re.S)}
assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in axioms.values())
assert all(n in axioms for n in dag['roots'])

def closure(root):
    seen, todo = set(), [root]
    while todo:
        n = todo.pop()
        if n in seen:
            continue
        seen.add(n)
        if n in nodes:
            todo += nodes[n]['type_edges'] + nodes[n]['value_edges']
    return seen

root = 'ImbalancedChen.P4AOriginalCertificateBaseCost.original_four_costs_lt_readable_bound'
reachable = closure(root)
required = ['ImbalancedChen.P4AOriginalCertificateBaseCost.original_four_costs_le_baseUpper_sum', 'ImbalancedChen.P2OriginalFirstIntegralEndpointSourceOnly.originalFirstIntegral_le_budget_base_one', 'ImbalancedChen.P2OriginalFirstIntegralEndpointSourceOnly.originalFirstIntegral_le_selected', 'ImbalancedChen.P2OriginalFirstIntegralEndpointSourceOnly.polynomial_upper_le_selected', 'ImbalancedChen.OriginalThirdFiniteReserveSourceOnly.idealFunctional_le_compact_add_Tnew', 'ImbalancedChen.OriginalThirdTailActualIdealSourceOnly.original_manuscript_tail_integral_le_Tnew', 'ImbalancedChen.P4AOriginalCompactCertificateConsumer.originalCompactThird_le_original_certificate', 'ImbalancedChen.P2OriginalCompactOriginalCertificateAcceptance.batch_sound', 'ImbalancedChen.P2OriginalCompactPrimitive2DLeaf.box_sound', 'ImbalancedChen.P4AOriginalCompactPrefix18Split.originalCompactThird_le_prefix18_add_fixed_dfs_drop18', 'ImbalancedChen.P4AOriginalCompactConcretePartition.originalCompactThird_eq_fixed_dfs_integrals', 'ImbalancedChen.P2OriginalCertificateBudget.baseUpper_sum_F031', 'ImbalancedChen.P2OriginalCertificateBudget.baseUpper_readable_bound_F031']
assert all(n in reachable for n in required), [n for n in required if n not in reachable]
assert not any('Local256' in n for n in reachable)
assert not any('CachedEndpointCandidate' in n or 'P4AOriginalFourPositiveEndpoints' in n or 'P4AActualJointDensitySchedule' in n for n in reachable)
gz = gzip.compress(dag_bytes, mtime=0)
(p / 'declaration-dag.json.gz').write_bytes(gz)
summary = dict(roots=dag['roots'], project_node_count=len(nodes), project_axioms=[],
               forbidden_reachable=[], actual_consumer=root,
               required_actual_dependencies={n: True for n in required},
               local256_dependencies=False, dag_gzip_bytes=len(gz), dag_gzip_sha256=sha(gz))
write('DAG_SUMMARY.json', summary)
write('AXIOMS.json', axioms)

prior_objects = {x['module']: x for x in read('PRIOR_IMPORT_BINDING.json')['objects']}
paths = (p / 'lean-path.txt').read_text().strip().split(':')
imports = []
for name in dag['import_modules']:
    if not (name.startswith('ImbalancedChen.') or name.startswith('Certificates.')):
        continue
    rel = Path(*name.split('.')).with_suffix('.olean')
    obj = next((Path(base) / rel for base in paths if (Path(base) / rel).is_file()), None)
    assert obj is not None, name
    b = obj.read_bytes()
    if name in prior_objects:
        assert sha(b) == prior_objects[name]['sha256'] and len(b) == prior_objects[name]['bytes'], name
    imports.append(dict(module=name, path=str(obj), resolved=str(obj.resolve()),
                        bytes=len(b), sha256=sha(b), new_this_round=name in names[:-1],
                        status='restored_by_recompilation' if name in names[:7] else ('new_consumer' if name==names[7] else 'borrowed_hash_verified')))
assert len(prior_objects)==98 and all(n in {x['module'] for x in imports} for n in prior_objects)
old={x['module']: x for x in imports if not x['new_this_round']}
identity = dict(count=len(imports), prior_compact_objects_verified=98, prior_compact_objects_rebuilt=0,
                historical_objects_restored_by_recompilation=7, borrowed_imports_verified=len(old),
                additional_borrowed_objects=len(old)-98, project_objects=imports, ordered_lean_path=paths)
write('IMPORT_IDENTITY.json', identity)
write('FAILED_ATTEMPTS.json', [{k:x[k] for k in ['module','phase','exit_code','seconds','source_sha256','object_bytes']} | dict(accepted=False, reason='Strict unnecessarySeqFocus lint' if 'Polynomial' in x['module'] else ('Consumer finite-index/rational-cast simplification' if 'P4AOriginalCertificateBaseCost' in x['module'] else 'Missing borrowed object in selected namespace overlay; existing compatible object then linked')) for x in restore_attempts+consumer_attempts if x['exit_code']!=0])
brief = [{k: x[k] for k in ['module', 'phase', 'exit_code', 'seconds', 'source_sha256',
                           'object_sha256', 'object_bytes']}
         | dict(log_sha256=sha(x['log'].encode())) for x in phases]
validation = dict(
    status='ORIGINAL_FOUR_COST_CONSUMER_STRICT_KERNEL_DAG_ACCEPTED_CONDITIONAL_CERTIFICATE',
    date='2026-12-09', timezone='Asia/Shanghai', workroot=str(p),
    source_parent_commit='aeb159bad4f4db2824344c70b56a11de919b8362',
    setup=read('SETUP.json'), phases=brief, phase_seconds=round(sum(x['seconds'] for x in phases), 3),
    new_objects=new, dag=summary, axioms=axioms, prior_compact_objects_verified=98, prior_compact_objects_rebuilt=0,
    historical_objects_restored_by_recompilation=7, borrowed_imports_verified=len(old),
    new_math_modules=1, diagnostic_modules=1, historical_restore_phase_seconds=round(sum(x['seconds'] for x in restore_phases),3),
    new_consumer_phase_seconds=round(sum(x['seconds'] for x in consumer_phases),3),
    evidence_classes=['LEAN_CONDITIONAL_CERTIFICATE', 'LEAN_CONDITIONAL_NUMERIC'],
    explicit_unpaid_premises=['hSource', 'hGeometry', 'hNumeric', 'hSum'],
    concrete_lean_rows_instantiated=False, external_certificate_scope=11290,
    remainder_upper_q80='144428569432343675334761', mixed_upper_q80='144431295236735014372135',
    frozen_compact_upper='11960259849166/100000000000000',
    four_cost_exact_upper='5285728388805867881866768249097336653/776248380350956730465309201218404352',
    four_cost_readable_upper='680932614173843/100000000000000',
    actual_functional='4/thirdPrefixTheta + P2FirstIntegralSeriesSourceOnly.originalFirstIntegral + actualExtendedThirdIdealFunctional',
    tail_counted_once=True, independent_reserves_included=False,
    all22_alias_chain_freshly_integrated=False, F037_physical_density_connected=False,
    scalar_comparison_kernel_verified=True,
    accepted_original_prefix=18, remaining_actual_integrals=11290,
    new_original_point_nodes=0, new_actual_original_leaves=0,
    F031='OPEN', F037='OPEN', new_frozen_F_closures=0, new_S1_root_closures=0,
    large_table_Lean_proof_deferred_by_user=True,
    active_resume_route='Original Python compact certificate + exact first and complete tail suppliers -> literal original F031 four costs; preserve the four finite premises')
write('VALIDATION.json', validation)

prior = Path('/workspace/f031-original-certificate-20261209.g1uajzoq')
old_config = json.loads((prior / 'cache-profile.json').read_text())
roots = {'project': '.'}
search = ['project:lib']
for i, path in enumerate(paths[1:], 1):
    roots['search' + str(i)] = path
    search.append('search' + str(i) + ':.')
for k, v in old_config['roots'].items():
    if k.startswith('package'):
        roots[k] = v
include = []
for n in names:
    rel = '/'.join(n.split('.'))
    include += ['project:src/' + rel + '.lean', 'project:lib/' + rel + '.olean']
evidence = ['SETUP.json', 'PRIOR_IMPORT_BINDING.json', 'IMPORT_IDENTITY.json',
            'NEW_OBJECT_IDENTITIES.json', 'DAG_SUMMARY.json', 'AXIOMS.json', 'VALIDATION.json',
            'FAILED_ATTEMPTS.json', 'declaration-dag.json.gz', 'metrics',
            'tools', 'run_modules.py', 'finalize_checkpoint.py',
            'original-basecost-restore-01_VALIDATION.json', 'original-basecost-restore-02_VALIDATION.json', 'original-basecost-restore-03_VALIDATION.json', 'original-basecost-consumer-01_VALIDATION.json', 'original-basecost-consumer-02_VALIDATION.json', 'SOURCE_REPAIR.json', 'BORROWED_OVERLAY.json', 'attempts']
config = dict(schema='lean-cache-config-v1', roots=roots, search_path=search,
              source_roots=['project:src'], modules=[], include=include,
              evidence=['project:' + x for x in evidence], dependency_roots=old_config['dependency_roots'])
write('cache-profile.json', config)
command = ['python3', str(p / 'tools/lean_cache.py'), 'backup', '--config', str(p / 'cache-profile.json'),
           '--project', str(p), '--lean', '/opt/lean/bin/lean', '--output', str(p / 'cache-bundle'), '--chunk-mib', '1']
t = time.monotonic()
r = subprocess.run(command, cwd=p, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
write('BACKUP_REPORT.json', dict(command=command, exit_code=r.returncode,
                                seconds=time.monotonic()-t, log=r.stdout))
assert r.returncode == 0, r.stdout
manifest = (p / 'cache-bundle/manifest.json').read_bytes()
m = json.loads(manifest)
archive = dict(manifest_sha256=sha(manifest), file_count=len(m['entries']),
               uncompressed_bytes=m['total_bytes'],
               assets=[dict(name=f.name, bytes=f.stat().st_size, sha256=sha(f.read_bytes()))
                       for f in sorted((p / 'cache-bundle').iterdir()) if f.is_file()],
               new_ordinary_objects=len(names), borrowed_verified_imports=len(old),
               standalone_complete_environment=False)
write('ARCHIVE.json', archive)
restore = Path(tempfile.mkdtemp(prefix='f031-original-basecost-restore-20261209.', dir='/workspace'))
for name in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'cache-profile.json']:
    (restore / name).write_bytes((p / name).read_bytes())
command = ['python3', str(p / 'tools/lean_cache.py'), 'restore', '--project', str(restore),
           '--config', str(restore / 'cache-profile.json'), '--lean', '/opt/lean/bin/lean',
           '--bundle', str(p / 'cache-bundle'), '--manifest-sha256', sha(manifest)]
t = time.monotonic()
r = subprocess.run(command, cwd=restore, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
assert r.returncode == 0, r.stdout
for name, x in old.items():
    obj = Path(x['resolved'])
    assert sha(obj.read_bytes()) == x['sha256']
    dest = (restore / 'lib' / Path(*name.split('.'))).with_suffix('.olean')
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.symlink_to(obj)
for x in new:
    rel = Path(*x['module'].split('.'))
    assert sha((restore / 'src' / rel).with_suffix('.lean').read_bytes()) == x['source_sha256']
    assert sha((restore / 'lib' / rel).with_suffix('.olean').read_bytes()) == x['object_sha256']
env = os.environ.copy()
env['LEAN_PATH'] = ':'.join([str(restore / 'lib')] + paths[1:])
probe = 'import OriginalCertificateBaseCostAudit\n#check ' + root + '\n'
r2 = subprocess.run(['/opt/lean/bin/lean', '-j1', '-M8192', '-DwarningAsError=true', '--stdin'],
                    input=probe, cwd=restore, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
assert r2.returncode == 0, r2.stdout
write('CHECKPOINT.json', dict(status='ARCHIVE_RESTORED_AND_ACCEPTED_IMPORTS_VERIFIED',
      restore_directory=str(restore), restore_exit_code=r.returncode, restore_log=r.stdout,
      import_exit_code=r2.returncode, import_log=r2.stdout, seconds=round(time.monotonic()-t, 3),
      new_object_hashes_verified=len(new), borrowed_import_hashes_verified=len(old),
      prior_compact_objects_rebuilt=0, historical_objects_restored_by_recompilation=7, archive=archive))
print(json.dumps(dict(status=validation['status'], DAG_nodes=len(nodes), old_imports=len(old),
      new_objects=len(new), manifest_sha256=sha(manifest), restore=str(restore))), flush=True)
