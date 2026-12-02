from pathlib import Path
import os,json,hashlib,subprocess,time
root=Path.cwd()
ctx=json.loads((root/'CONTEXT.json').read_text())
env=os.environ.copy()
env['LEAN_PATH']=':'.join(ctx['LEAN_PATH'])
modules=['ActualSieveGapTailDecay', 'ActualSieveGapTailBounds', 'ActualThirdPrefixTailIntegralCore', 'ActualExtendedThirdIdealCap', 'SymmetricTriangleIntegral', 'ActualExtendedThirdClosedIntegral', 'ActualExtendedThirdCompactKernelApproximation', 'Part4ActualThirdTailBound', 'P2CompleteThirdTailIntegral']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
normal=[];kernel=[];audit=[]
def run(cmd,label,timeout=180):
 t=time.monotonic()
 r=subprocess.run(cmd,cwd=root/'src',env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=timeout)
 log=root/'logs'/label
 log.write_bytes(r.stdout)
 row={'command':cmd,'exit_code':r.returncode,'seconds':round(time.monotonic()-t,3),'log':label,'log_sha256':sha(log)}
 if r.returncode: print(r.stdout.decode(errors='replace')[:12000],flush=True)
 print(json.dumps(row),flush=True)
 if r.returncode: raise SystemExit(r.returncode)
 return row
for n in modules:
 p=root/'src/ImbalancedChen'/(n+'.lean');o=root/'lib/ImbalancedChen'/(n+'.olean')
 assert not o.is_symlink()
 h=sha(p)
 r=run([ctx['lean'],'-DwarningAsError=true','-o',str(o),str(p.relative_to(root/'src'))],n+'.normal.log')
 assert h==sha(p)
 normal.append({'module':'ImbalancedChen.'+n,'source_sha256':h,'olean_sha256':sha(o),**r})
 (root/'NORMAL.json').write_text(json.dumps(normal,indent=2))
for n in modules:
 name='ImbalancedChen.'+n
 row=run([ctx['checker'],'--verbose',name],n+'.kernel.log')
 output=(root/'logs'/row['log']).read_text()
 assert 'replaying '+name in output
 kernel.append({'module':name,'replay_marker_present':True,**row})
 (root/'KERNEL.json').write_text(json.dumps(kernel,indent=2))
a=run([ctx['lean'],'-DwarningAsError=true','-DmaxHeartbeats=4000000','-DmaxRecDepth=100000',str(root/'ModuleAudit.lean')],'ModuleAudit.log',300)
audit.append({'source_sha256':sha(root/'ModuleAudit.lean'),**a})
decls=[];closures=[];counts={}
for line in (root/'logs/ModuleAudit.log').read_text().splitlines():
 if line.startswith('F033_DECL '): decls.append(json.loads(line.split(' ',1)[1]))
 elif line.startswith('F033_CLOSURE '): closures.append(json.loads(line.split(' ',1)[1]))
 elif line.startswith('F033_MODULE '):
  _,m,n=line.split();counts[m]=int(n);print(line,flush=True)
 elif line.startswith('F033_COUNT '):print(line,flush=True)
assert len(closures)==6 and len(decls)==sum(counts.values())
for c in closures:print('CLOSURE',c['root'],len(c['reached']),len(c['boundary']),flush=True)
assert all(set(c['required']).issubset(c['reached']) for c in closures)
assert all(set(d['axioms']).issubset({'propext','Classical.choice','Quot.sound'}) for d in decls)
objects={}
for n in modules:
 s=(root/'src/ImbalancedChen'/(n+'.lean')).read_text()
 for ln in s.splitlines():
  if not ln.startswith('import '):continue
  imp=ln.split()[1]
  if not imp.startswith('ImbalancedChen.'):continue
  p=root/'lib'/(imp.replace('.','/')+'.olean')
  assert p.exists()
  objects[imp]={'resolved_path':str(p.resolve()),'olean_sha256':sha(p)}
result={'status':'PASS','context':ctx,'normal':normal,'kernel':kernel,'audit':audit,'declaration_counts':counts,'declarations':decls,'project_closures':closures,'direct_import_objects':objects,'scope':'component verification using recorded compatible cache; not a fresh branch build or final root closure'}
(root/'VALIDATION_RESULTS.json').write_text(json.dumps(result,ensure_ascii=False,indent=2))
print('FINAL_F033_ACCEPTANCE_PASS',flush=True)
