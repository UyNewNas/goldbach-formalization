"""F031 production Row-local stage: reuse exact existing objects, audit real local checks.
Does not prove Guarded binding, GroupFacts, or CanonicalInputs."""
import pathlib,json,os,hashlib,subprocess,re
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
OLD=pathlib.Path('/workspace/f031-v31-allchunk-emitter.BZAVmK')
SRC=P/'src'; LIB=P/'lib'; R=P/'receipts'; A=P/'audit'
ALLOW={'propext','Classical.choice','Quot.sound'}
def require(ok,msg):
 if not ok:raise RuntimeError(msg)
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(2**20),b''):h.update(b)
 return h.hexdigest()
def run(cmd,cwd,env,log,timeout=240):
 with log.open('wb') as f:r=subprocess.run(cmd,cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=timeout)
 require(r.returncode==0,str(log)+'\n'+log.read_text(errors='replace')[-4000:])
def observe(path,label):
 f=A/(label+'.lean');log=A/(label+'.log')
 f.write_text('import DirectProviderCore\nimport SourceBinding\nimport GuardedReaderBinding\nimport CanonicalRootContract\nimport ImbalancedChen.P4AOriginalCompactConcretePartition\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  for m in env.header.moduleNames do\n    let p ← Lean.findOLean m\n    IO.println s!"F031_IMPORT\\t{m}\\t{p}"\n')
 run(['/opt/lean/bin/lean','-j1','-M8500','-DwarningAsError=true',f.name],A,dict(os.environ,LEAN_PATH=path),log)
 return {l.split('\t')[1]:pathlib.Path(l.split('\t')[2]).resolve() for l in log.read_text().splitlines() if l.startswith('F031_IMPORT\t')}
def main():
 base=json.loads((A/'LOCKED_IMPORTS.json').read_text())
 original=f'{OLD}/lib:/workspace/f031-v31-canonical-validation.7dIsFT/lib:/workspace/f031-atomic-blueprint-20261210/implementation-v3.1/n-generic/lib:'+pathlib.Path('/workspace/f031-v31-canonical-fix-20261211/lean-path.txt').read_text().strip()
 observed=observe(original,'RowLocalOriginalClosure'); files={}
 for n,obj in sorted(observed.items()):
  rel=pathlib.Path(*n.split('.'))
  for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig']:
   f=obj.with_suffix(suffix)
   if not f.is_file():continue
   key=str(rel.with_suffix(suffix));h=sha(f)
   if key in base:require(h==base[key]['sha256'],'row/base conflict '+key)
   files[key]={'target':str(f),'sha256':h}
 combined=P/'row-local-imports';combined.mkdir(exist_ok=True)
 for rel,v in files.items():
  target=pathlib.Path(v['target']);dst=combined/rel;dst.parent.mkdir(parents=True,exist_ok=True)
  if not dst.is_symlink():dst.symlink_to(target)
  require(dst.resolve()==target.resolve(),'row lock path '+rel)
 lock=A/'ROW_LOCAL_IMPORT_LOCK.json';lock.write_text(json.dumps(files,sort_keys=True,separators=(',',':'))+'\n');lh=sha(lock)
 def check_lock():
  require(sha(lock)==lh,'changed row lock')
  for rel,v in files.items():
   f=combined/rel
   require(f.resolve()==pathlib.Path(v['target']).resolve() and sha(f)==v['sha256'],'changed dependency '+rel)
 live=observe(str(combined),'RowLocalIsolatedClosure');require(live==observed,'isolated closure mismatch');check_lock()
 print('ROW_LOCAL_IMPORT_PASS',len(live),len(files),lh,flush=True)
 env=dict(os.environ,LEAN_PATH=f'{LIB}:{combined}')
 opts=['-j1','-M8500','-DwarningAsError=true','-DmaxRecDepth=20000','-DmaxHeartbeats=4000000']
 tools={n:sha(pathlib.Path('/opt/lean/bin')/n) for n in ['lean','leanchecker']}
 man={x['module']:x for x in json.loads((A/'PRODUCTION_ROW_LOCAL_SOURCE_MANIFEST.json').read_text())}
 plan={x['module']:x for x in json.loads((SRC/'BATCH_PLAN.json').read_text())}
 for v in json.loads((A/'ROW_LOCAL_REUSE_PLAN.json').read_text()):
  m=v['module'];ns='F031'+m;p=plan[m];s=SRC/(m+'.lean');o=LIB/(m+'.olean')
  require(sha(s)==man[m]['source_sha256'],'source identity '+m)
  prev=OLD/'lib'/(m+'.olean');prior=OLD/'src'/(m+'.lean')
  reuse=sha(s)==v['source_sha256']==sha(prior) and sha(prev)==v['object_sha256']
  if o.exists():require(sha(o)==sha(prev) and reuse,'unexpected existing object '+m)
  strict=R/(m+'.local.strict.log');kernel=R/(m+'.local.kernel.log')
  family={}
  if reuse:
   # Lean 4.33 module replay needs the complete object family, not just .olean.
   family={}
   for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig']:
    src=prev.with_suffix(suffix);dst=o.with_suffix(suffix)
    if not src.is_file():
     require(not dst.exists(),'unexpected sidecar '+str(dst));continue
    if not dst.exists():dst.symlink_to(src)
    require(dst.resolve()==src.resolve() and sha(dst)==sha(src),'object family mismatch '+str(dst))
    family[suffix]=sha(src)
   require('.olean' in family,'missing object')
   print('ROW_LOCAL_REUSE_FAMILY',m,json.dumps(family,sort_keys=True),flush=True)
   # Preserve actual prior strict log instead of inventing a new compile result.
   oldlog=OLD/(m+('.split.strict.log' if m=='V31Batch3511_000' else '.strict.log'))
   require(oldlog.is_file(),'missing old strict log '+m)
   strict.write_bytes(oldlog.read_bytes())
  else:run(['/opt/lean/bin/lean',*opts,'--root='+str(SRC),'-o',str(o),str(s)],SRC,env,strict)
  run(['/opt/lean/bin/leanchecker','-v',m],LIB,env,kernel)
  name=m+'LocalAudit';af=A/(name+'.lean');ao=LIB/(name+'.olean')
  types={'source_checked':f'sourceCheck {ns}.entries {ns}.source=true','source_bound':f'{ns}.rows.map Row.rect={ns}.source.map toRect','sum_checked':f'({ns}.rows.map Row.upper).sum=({p["charge"]} : ℤ)','logs_checked':f'{ns}.logs.all (fun e => checkLog e.1 e.2)=true','geometry_checked':f'{ns}.rows.all (geometryCheck {ns}.l)=true','numeric_checked':f'{ns}.rows.all (numericCheck (directIntegral {ns}.t {ns}.a) {ns}.l)=true'}
  ss=['import '+m,'open ImbalancedChen','open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast','open P2OriginalCompactPrimitive2DCheckedRows P2OriginalCompactPrimitive2DQuery','open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf','open P2OriginalCompactOriginalCertificateAcceptance','open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition','open Certificates.P2HistoricQ80DefectLookup','open F031V31',f'namespace {name}',f'theorem exactSource : {ns}.source = {p["source_slice"]} := rfl']
  for k,t in types.items():ss.extend([f'theorem exact_{k} : {t} := {ns}.{k}',f'#print axioms {ns}.{k}'])
  ss.extend([f'end {name}','']);af.write_text('\n'.join(ss))
  al=R/(name+'.strict.log');ak=R/(name+'.kernel.log')
  run(['/opt/lean/bin/lean',*opts,'--root='+str(A),'-o',str(ao),str(af)],A,env,al)
  run(['/opt/lean/bin/leanchecker','-v',name],LIB,env,ak)
  ax={}
  for k in types:
   n=ns+'.'+k
   matches=re.findall(r"^'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*$",al.read_text(),re.M)
   require(len(matches)==1,'axiom audit '+n)
   vals={a.strip() for a in matches[0].split(',') if a.strip()};require(vals<=ALLOW,'forbidden axiom '+n);ax[n]=sorted(vals)
  check_lock();require(sha(s)==man[m]['source_sha256'],'changed source')
  if reuse:
   require(all(sha(o.with_suffix(k))==h and sha(prev.with_suffix(k))==h for k,h in family.items()),'changed reused object family')
  require(tools=={n:sha(pathlib.Path('/opt/lean/bin')/n) for n in tools},'changed compiler')
  rec=dict(status='PRODUCTION_ROW_LOCAL_PASS',module=m,scope='LOCAL_CHECKS_ONLY',source_sha256=sha(s),object_sha256=sha(o),strict_exit=0,kernel_exit=0,reused_object=reuse,reused_object_family=family,strict_log_sha256=sha(strict),kernel_log_sha256=sha(kernel),audit_source_sha256=sha(af),audit_object_sha256=sha(ao),audit_strict_log_sha256=sha(al),audit_kernel_log_sha256=sha(ak),import_lock_sha256=lh,compiler_sha256=tools,expected_types=types,axioms=ax,groupFacts_accepted=False)
  (R/(m+'.local.json')).write_text(json.dumps(rec,indent=2)+'\n');print('PRODUCTION_ROW_LOCAL_PASS',json.dumps(rec),flush=True)
if __name__=='__main__':main()
