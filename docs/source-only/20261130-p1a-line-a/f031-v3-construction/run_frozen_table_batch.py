from pathlib import Path
import gzip,json,hashlib,sys,re,os,subprocess,time
root=Path('/workspace/f031-atomic-blueprint-20261210')
base=root/'construction-v3'
start,end=map(int,sys.argv[1:3]);module=sys.argv[3];prior=base/sys.argv[4]
freeze=json.loads((root/'F031_V3_DESIGN_FREEZE.json').read_text())
assert freeze['status']=='DESIGN_FROZEN_READY_FOR_BOUNDED_CONSTRUCTION'
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
r=json.loads((prior/'VALIDATION.json').read_text())
assert r['status']=='STRICT_AND_INDEPENDENT_KERNEL_ACCEPTED' and r['last_table_node']==start-1
assert sha(prior/'lib'/(r['module']+'.olean'))==r['object_sha256']
assert sha(prior/'src'/(r['module']+'.lean'))==r['source_sha256']
assert sha(root/'F031_V3_CONSTRUCTION_GRAPH.jsonl.gz')==freeze['graph_sha256']
p=base/f'table-{start:06}-{end:06}'
(p/'src').mkdir(parents=True,exist_ok=True);(p/'lib').mkdir(exist_ok=True)
nodes={};lookups={}
with gzip.open(root/'F031_V3_CONSTRUCTION_GRAPH.jsonl.gz','rt') as f:
 for l in f:
  a=json.loads(l);id=a['id']
  if not id.startswith('T.'):continue
  i=int(id[2:])
  if start-16384<=i<=end-16384:lookups[i]=a
  if start<=i<=end:nodes[i]=a
  if i==end:break
assert list(nodes)==list(range(start,end+1))
assert list(lookups)==list(range(start-16384,end-16384+1))
def literal(v):return '(HistoricNode.mk '+' '.join('('+x+' : ℤ)' for x in v)+')'
s=['import '+r['module'],'open ImbalancedChen','open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast','open P2OriginalCompactPrimitive2DCheckedRows','namespace F031V3Construction']
for i,a in lookups.items():
 assert a['rule']=='INITIAL_PREFIX_LITERAL'
 s.append(f"theorem lookup_{i} : {a['output']} := initial_prefix {i} (by decide +kernel)")
for i,a in nodes.items():
 j=i-16384;old=[literal(v) for v in a['bindings']['old_values']]
 assert a['rule']=='T01_DIRECT_TABLE_STEP' and a['inputs']==['R.TABLESTEP',f'T.{i-1:06}',f'T.{j-1:06}',f'T.{j:06}']
 s.extend([f"theorem table_{i} : {a['output']} := by",
 f"  have hgt : {a['local_checks'][0]['output']} := by decide +kernel",
 f"  have hmax : {a['local_checks'][1]['output']} := by decide +kernel",
 f"  have hc : {a['local_checks'][2]['output']} := by decide +kernel",
 f"  have hp : lookup tableArray ({i}-1) = {old[0]} := table_{i-1}",
 f"  have hu : lookup tableArray ({i}-16384-1) = {old[1]} := lookup_{j-1}",
 f"  have hv : lookup tableArray ({i}-16384) = {old[2]} := lookup_{j}",
 f"  rw [table_step {i} (by decide +kernel) hmax]",
 f"  simpa only [update, if_neg (show ¬ ({i}:ℕ) ≤ 2*16384 from by decide +kernel), hp, hu, hv] using hc"])
for i in lookups:s.append(f'#print axioms F031V3Construction.lookup_{i}')
for i in nodes:s.append(f'#print axioms F031V3Construction.table_{i}')
s.append('end F031V3Construction')
src=p/'src'/(module+'.lean');obj=p/'lib'/(module+'.olean')
src.write_text('\n'.join(s)+'\n')
inputs=p/'NODE_INPUTS.json'
inputs.write_text(json.dumps({'table_nodes':list(nodes.values()),'lookup_nodes':list(lookups.values())},indent=2)+'\n')
print('GENERATED',len(nodes),'TABLE',len(lookups),'LOOKUP',flush=True)
env=os.environ.copy();env['LEAN_PATH']=str(p/'lib')+':'+(prior/'lean-path.txt').read_text().strip()
(p/'lean-path.txt').write_text(env['LEAN_PATH']+'\n')
commands={'strict':['/opt/lean/bin/lean','-j1','-M12000','-DwarningAsError=true','-DmaxRecDepth=20000','-DmaxHeartbeats=4000000','--root='+str(p/'src'),'-o',str(obj),str(src)],'kernel':['/opt/lean/bin/leanchecker','-v',module]}
metrics={}
for phase,cmd in commands.items():
 t=time.monotonic()
 with (p/(phase+'.log')).open('w') as f:
  v=subprocess.run(['/usr/bin/time','-v','-o',str(p/(phase+'.time'))]+cmd,cwd=p/('src' if phase=='strict' else 'lib'),env=env,stdout=f,stderr=subprocess.STDOUT)
 print(phase.upper(),'EXIT=',v.returncode,'elapsed',round(time.monotonic()-t,3),flush=True)
 print('\n'.join((p/(phase+'.log')).read_text().splitlines()[-5:]),flush=True)
 if v.returncode:sys.exit(1)
 metrics[phase]=(p/(phase+'.time')).read_text()
ax={}
for l in (p/'strict.log').read_text().splitlines():
 m=re.fullmatch(r"'F031V3Construction\.(\w+)' depends on axioms: \[(.*?)\]",l)
 if m:ax[m[1]]=m[2].split(', ')
assert set(ax)=={f'lookup_{i}' for i in lookups}|{f'table_{i}' for i in nodes},len(ax)
assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in ax.values())
receipt={'formula':'F031','design_version':'V3','design_freeze_commit':'60011c39aeb16ba4ccb09fce9974411823cbcb5b','status':'STRICT_AND_INDEPENDENT_KERNEL_ACCEPTED','module':module,'first_table_node':start,'last_table_node':end,'new_table_nodes':len(nodes),'new_initial_lookup_nodes':len(lookups),'local_checks':sum(len(v['local_checks']) for v in list(nodes.values())+list(lookups.values())),'strict_exit':0,'kernel_exit':0,'source_sha256':sha(src),'object_sha256':sha(obj),'input_sha256':sha(inputs),'strict_log_sha256':sha(p/'strict.log'),'kernel_log_sha256':sha(p/'kernel.log'),'axioms_by_declaration':ax,'source_bytes':src.stat().st_size,'object_bytes':obj.stat().st_size,'next_table_node':end+1,'previous_object_sha256':r['object_sha256'],'metrics':metrics}
(p/'VALIDATION.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('BATCH_ACCEPTED',json.dumps({k:v for k,v in receipt.items() if k not in ('axioms_by_declaration','metrics')}),flush=True)

