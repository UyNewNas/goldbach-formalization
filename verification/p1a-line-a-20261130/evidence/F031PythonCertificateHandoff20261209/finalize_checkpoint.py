"""Seal only already successful proof objects and preserve failed candidates.

No mathematical or large numerical work is performed by this script.
"""
from pathlib import Path
import gzip, hashlib, json, os, re, subprocess, sys, tempfile, time

p = Path(__file__).resolve().parent
sha = lambda b: hashlib.sha256(b).hexdigest()
write = lambda n, v: (p / n).write_text(json.dumps(v, indent=2, ensure_ascii=False) + '\n')
names = ['ImbalancedChen.P4AOriginalCompactBlock443Consumer',
         'ImbalancedChen.P2OriginalCompactPrimitive2DLocal256',
         'ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Affine',
         'ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Pilot',
         'ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Core',
         'ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Paired',
         'ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Fringe',
         'ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Outer',
         'Local256MethodAcceptance']
labels = ['block443', 'local256-retry2', 'local256-retry2'] + ['local256-adapters'] * 5 + ['method-acceptance']
records, new = [], []
for name, label in zip(names, labels):
    rel = Path(*name.split('.'))
    src, obj = (p/'src'/rel).with_suffix('.lean'), (p/'lib'/rel).with_suffix('.olean')
    sb, ob = src.read_bytes(), obj.read_bytes()
    assert not obj.is_symlink()
    phases = [x for x in json.loads((p/(label+'_VALIDATION.json')).read_text())['phases'] if x['module'] == name]
    assert len(phases) == 2 and {x['phase'] for x in phases} == {'strict', 'kernel'}
    for x in phases:
        assert x['exit_code'] == 0 and x['source_sha256'] == sha(sb) and x['object_sha256'] == sha(ob), name
        records.append({**x, 'raw_log_file': label+'_VALIDATION.json'})
    new.append({'module': name, 'source_bytes': len(sb), 'source_sha256': sha(sb),
                'object_bytes': len(ob), 'object_sha256': sha(ob), 'ordinary_file': True})
write('NEW_OBJECT_IDENTITIES.json', new)

dag_bytes = (p/'src/declaration-dag.json').read_bytes()
dag = json.loads(dag_bytes)
nodes = {x['name']: x for x in dag['nodes']}
assert len(nodes) == dag['project_node_count']
assert not [x for x in nodes.values() if x['kind'] == 'axiom']
edges = set(nodes)
for x in nodes.values(): edges.update(x['type_edges'] + x['value_edges'])
assert not [n for n in edges if any(s in n for s in ['sorryAx', 'ofReduceBool', 'trustCompiler', 'native_decide'])]
logs = '\n'.join(x['log'] for x in records if x['phase'] == 'strict')
axioms = {n: sorted(re.findall(r'[A-Za-z_][A-Za-z0-9_.]*', v))
          for n, v in re.findall(r"'([^']+)' depends on axioms:\s*\[(.*?)\]", logs, re.S)}
assert all(set(v) <= {'propext', 'Classical.choice', 'Quot.sound'} for v in axioms.values())
assert all(n in axioms for n in dag['roots'])
def closure(start):
    seen, todo = set(), [start]
    while todo:
        n = todo.pop()
        if n in seen: continue
        seen.add(n)
        if n in nodes: todo += nodes[n]['type_edges'] + nodes[n]['value_edges']
    return seen
outer_root = 'ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Outer.piece_physical_sound'
outer = closure(outer_root)
required_outer = [
    'ImbalancedChen.P2OriginalCompactPrimitive2DLocal256.interval_sound',
    'ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Affine.integral_sound',
    'ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Core.actual_core_proxy_mean_sound',
    'ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Fringe.fringe_proxy_sound',
    'ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Paired.pairedUpper_sound',
    'ImbalancedChen.P2OriginalCompactPrimitive2DCore.core_new_mean',
    'ImbalancedChen.P2OriginalCompactPrimitive2DCore.core_old_chord_mean',
    'ImbalancedChen.P2OriginalCompactPrimitive2DOuter.actual_kernel_le_proxy',
    'ImbalancedChen.P2OriginalCompactPrimitive2DOuter.proxyKernel_integral_eq']
assert all(n in outer for n in required_outer)
pilot = closure('ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Pilot.pilot_last8_actual')
assert 'F031CheckedRows.prefix0007' in pilot
assert 'ImbalancedChen.P2OriginalCompactPrimitive2DLocal256.runFrom_zero_sound' in pilot
assert 'ImbalancedChen.P2OriginalCompactPrimitive2DLocal256.runFrom_eq_prefix_difference' in pilot
block = closure('ImbalancedChen.P4AOriginalCompactBlock443Consumer.originalCompactThird_le_prefix18_block443_add_remainder')
assert 'ImbalancedChen.P4AOriginalCompactBlock443Consumer.block443Integral_eq_rows' in block
assert 'ImbalancedChen.P4AOriginalCompactConcretePartition.originalCompactThird_eq_fixed_dfs_integrals' in block
gz = gzip.compress(dag_bytes, mtime=0); (p/'declaration-dag.json.gz').write_bytes(gz)
summary = {'roots': dag['roots'], 'project_node_count': len(nodes), 'project_axioms': [],
           'forbidden_reachable': [], 'actual_outer_root': outer_root,
           'required_actual_outer_dependencies': {n: True for n in required_outer},
           'pilot_reuses_prefix0007': True, 'pilot_direct_interval_and_integer_difference_connected': True,
           'block443_actual_original_partition_connected': True,
           'old_affine_zero_slope_API_reuse_permitted': True,
           'dag_gzip_sha256': sha(gz), 'dag_gzip_bytes': len(gz)}
write('DAG_SUMMARY.json', summary); write('AXIOMS.json', axioms)

old = {x['module']: x for x in json.loads((p/'PRIOR_IMPORT_BINDING.json').read_text())['objects']}
for n in ['SUPPLEMENTAL_IMPORT_BINDING.json', 'CHECKED_PREFIX_IMPORT_BINDING.json']:
    for x in json.loads((p/n).read_text()): old[x['module']] = x
new_names = set(names[:-1]); imports = []
for n in dag['import_modules']:
    if not (n.startswith('ImbalancedChen.') or re.fullmatch(r'Block\d{4}', n)): continue
    q = (p/'lib'/Path(*n.split('.'))).with_suffix('.olean'); b = q.read_bytes()
    if n in old: assert sha(b) == old[n]['sha256'] and len(b) == old[n]['bytes'], n
    else: assert n in new_names, n
    imports.append({'module': n, 'path': str(q), 'resolved': str(q.resolve()), 'bytes': len(b),
                    'sha256': sha(b), 'new_this_round': n in new_names})
assert len(old) == 107 and all(n in {x['module'] for x in imports} for n in old)
identity = {'count': len(imports), 'old_imports_verified': len(old), 'old_objects_rebuilt': 0,
            'project_objects': imports, 'ordered_lean_path': (p/'lean-path.txt').read_text().strip().split(':')}
write('IMPORT_IDENTITY.json', identity)

failed = []
for f in sorted(p.glob('*_VALIDATION.json')):
    for x in json.loads(f.read_text())['phases']:
        if x['exit_code'] != 0:
            failed.append({k: x[k] for k in ['module', 'phase', 'exit_code', 'seconds', 'source_sha256', 'object_bytes']} |
                          {'raw_log_file': f.name, 'accepted': False, 'new_coverage': 0})
write('FAILED_ATTEMPTS.json', failed)
brief = [{k: x[k] for k in ['module','phase','exit_code','seconds','source_sha256','object_sha256','object_bytes','raw_log_file']}
         | {'log_sha256': sha(x['log'].encode())} for x in records]
validation = {'status': 'EIGHT_PROOF_MODULES_STRICT_KERNEL_DAG_ACCEPTED_CHECKPOINT',
              'date': '2026-12-09', 'timezone': 'Asia/Shanghai', 'workroot': str(p),
              'source_parent_commit': '7a3c133327281576f7c12bbdbff1cce2abe9314f',
              'setup': json.loads((p/'SETUP.json').read_text()), 'phases': brief,
              'phase_seconds': round(sum(x['seconds'] for x in records),3),
              'new_objects': new, 'dag': summary, 'axioms': axioms,
              'old_imports_verified': len(old), 'old_objects_rebuilt': 0,
              'new_local256_cells': 16, 'new_original_point_nodes': 0,
              'new_actual_original_leaves': 0, 'accepted_original_prefix': 18,
              'remaining_actual_integrals': 11290, 'conditional_remaining_after_block443': 11103,
              'F031': 'OPEN', 'F037': 'OPEN', 'new_frozen_F_closures': 0, 'new_S1_root_closures': 0,
              'large_table_Lean_proof_deferred_by_user': True,
              'active_resume_route': 'Python original certificate data + reused generic Lean acceptance proof + original integral consumer',
              'Local256_route': 'preserved accepted method backup; not current production route',
              'unaccepted_candidates': {'Local256Leaf': 'strict parser failure', 'Local256Block443': 'uncompiled'},
              'publication': 'explicitly authorized by the latest user message'}
write('VALIDATION.json', validation)

prior = Path('/workspace/f031-row15-d9-20261209.abgq2iw4')
old_config = json.loads((prior/'cache-profile.json').read_text())
paths = identity['ordered_lean_path']; roots = {'project': '.'}; search = ['project:lib']
for i,path in enumerate(paths[1:],1): roots['search'+str(i)] = path; search.append('search'+str(i)+':.')
for k,v in old_config['roots'].items():
    if k.startswith('package'): roots[k] = v
include = []
for n in names:
    rel = '/'.join(n.split('.'))
    include += ['project:src/'+rel+'.lean', 'project:lib/'+rel+'.olean']
evidence = ['SETUP.json','PRIOR_IMPORT_BINDING.json','SUPPLEMENTAL_IMPORT_BINDING.json',
            'CHECKED_PREFIX_IMPORT_BINDING.json','IMPORT_IDENTITY.json','NEW_OBJECT_IDENTITIES.json',
            'DAG_SUMMARY.json','AXIOMS.json','VALIDATION.json','FAILED_ATTEMPTS.json',
            'declaration-dag.json.gz','metrics','attempts','tools','run_modules.py','finalize_checkpoint.py']
evidence += [x.name for x in p.glob('*_VALIDATION.json')]
config = {'schema':'lean-cache-config-v1','roots':roots,'search_path':search,
          'source_roots':['project:src'],'modules':[],'include':include,
          'evidence':['project:'+x for x in evidence], 'dependency_roots':old_config['dependency_roots']}
write('cache-profile.json', config)
cmd = ['python3',str(p/'tools/lean_cache.py'),'backup','--config',str(p/'cache-profile.json'),
       '--project',str(p),'--lean','/opt/lean/bin/lean','--output',str(p/'cache-bundle'),'--chunk-mib','1']
t=time.monotonic(); r=subprocess.run(cmd,cwd=p,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
write('BACKUP_REPORT.json',{'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-t,'log':r.stdout})
assert r.returncode == 0, r.stdout
manifest=(p/'cache-bundle/manifest.json').read_bytes(); m=json.loads(manifest)
archive={'manifest_sha256':sha(manifest),'file_count':len(m['entries']),'uncompressed_bytes':m['total_bytes'],
         'assets':[{'name':x.name,'bytes':x.stat().st_size,'sha256':sha(x.read_bytes())}
                   for x in sorted((p/'cache-bundle').iterdir()) if x.is_file()],
         'new_ordinary_objects':len(names),'borrowed_verified_imports':len(old),'standalone_complete_environment':False}
write('ARCHIVE.json',archive)
restore=Path(tempfile.mkdtemp(prefix='f031-method-restore-20261209.',dir='/workspace'))
for n in ['lean-toolchain','lakefile.toml','lake-manifest.json','cache-profile.json']:
    (restore/n).write_bytes((p/n).read_bytes())
cmd=['python3',str(p/'tools/lean_cache.py'),'restore','--project',str(restore),'--config',str(restore/'cache-profile.json'),
     '--lean','/opt/lean/bin/lean','--bundle',str(p/'cache-bundle'),'--manifest-sha256',sha(manifest)]
t=time.monotonic();r=subprocess.run(cmd,cwd=restore,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
assert r.returncode == 0,r.stdout
for n,x in old.items():
    q=Path(x['resolved']);b=q.read_bytes();assert sha(b)==x['sha256']
    dst=(restore/'lib'/Path(*n.split('.'))).with_suffix('.olean');dst.parent.mkdir(parents=True,exist_ok=True);dst.symlink_to(q)
for x in new:
    rel=Path(*x['module'].split('.'))
    assert sha((restore/'src'/rel).with_suffix('.lean').read_bytes())==x['source_sha256']
    assert sha((restore/'lib'/rel).with_suffix('.olean').read_bytes())==x['object_sha256']
env=os.environ.copy();env['LEAN_PATH']=':'.join([str(restore/'lib')]+paths[1:])
cmd2=['/opt/lean/bin/lean','-j1','-M8192','-DwarningAsError=true','--stdin']
probe='import Local256MethodAcceptance\n#check ImbalancedChen.P2OriginalCompactPrimitive2DLocal256Outer.piece_physical_sound\n'
r2=subprocess.run(cmd2,input=probe,cwd=restore,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
assert r2.returncode==0,r2.stdout
write('CHECKPOINT.json',{'status':'ARCHIVE_RESTORED_AND_ACCEPTED_IMPORTS_VERIFIED','restore_directory':str(restore),
      'restore_exit_code':r.returncode,'restore_log':r.stdout,'import_exit_code':r2.returncode,'import_log':r2.stdout,
      'seconds':round(time.monotonic()-t,3),'new_object_hashes_verified':len(new),
      'borrowed_import_hashes_verified':len(old),'old_objects_rebuilt':0,'archive':archive})
print(json.dumps({'status':validation['status'],'DAG_nodes':len(nodes),'old_imports':len(old),
                  'new_objects':len(new),'manifest_sha256':sha(manifest),'restore':str(restore)}),flush=True)
