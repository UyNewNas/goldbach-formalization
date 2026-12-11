"""Frozen V3.1 first non-historical production range proofs.
Uses exact generated source and concrete full dispatch. No conditional pilot credit."""
import pathlib, json, hashlib, re, os, subprocess
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
SRC=P/'src';LIB=P/'lib';R=P/'receipts';LOCK=P/'audit/LOCKED_IMPORTS.json'
ALLOW={'propext','Classical.choice','Quot.sound'}
def sha(f):
 h=hashlib.sha256()
 with f.open('rb') as r:
  for b in iter(lambda:r.read(2**20),b''):h.update(b)
 return h.hexdigest()
def check_lock():
 for rel,v in json.loads(LOCK.read_text()).items():
  f=P/'locked-imports'/rel
  if f.resolve()!=pathlib.Path(v['target']).resolve() or sha(f)!=v['sha256']:raise RuntimeError('import identity '+rel)
def run(cmd,cwd,env,log):
 with log.open('wb') as f:subprocess.run(cmd,cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT,check=True,timeout=240)
def axioms(log,name):
 m=re.findall(r"^'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*$",log.read_text(),re.M)
 if len(m)!=1:raise RuntimeError('axiom audit missing '+name)
 a={x.strip() for x in m[0].split(',') if x.strip()}
 if not a<=ALLOW:raise RuntimeError('axiom audit rejected '+name+str(a))
 return sorted(a)
def main():
 check_lock();lh=sha(LOCK)
 man={x['module']:x for x in json.loads((SRC/'CANONICAL_EMISSION_MANIFEST.json').read_text())}
 dispatch=R/'V31CanonicalDispatch.json';d=json.loads(dispatch.read_text())
 if d['scope']!='PRODUCTION_FULL_CANONICAL_DISPATCH_ONLY' or d['strict_exit']!=0 or d['kernel_exit']!=0 or d['import_lock_sha256']!=lh or d['source_sha256']!=man[d['module']]['sha256'] or d['object_sha256']!=sha(LIB/'V31CanonicalDispatch.olean'):raise RuntimeError('full dispatch not accepted')
 if len(d['parents'])!=80:raise RuntimeError('full dispatch parent count')
 for n,v in d['parents'].items():
  if sha(R/(n+'.json'))!=v['receipt_sha256'] or sha(LIB/(n+'.olean'))!=v['object_sha256']:raise RuntimeError('page receipt identity '+n)
 dispatch_hash=sha(dispatch)
 env=dict(os.environ,LEAN_PATH=str(LIB)+':'+str(P/'locked-imports'))
 opts=['-j1','-M8500','-DwarningAsError=true','-DmaxRecDepth=20000','-DmaxHeartbeats=4000000']
 tool_hashes={n:sha(pathlib.Path('/opt/lean/bin')/n) for n in ['lean','leanchecker']}
 for spec in json.loads((P/'audit/FIRST_RANGE_PROOF_PLAN.json').read_text()):
  m=spec['module'];f=SRC/(m+'.lean');obj=LIB/(m+'.olean')
  if sha(f)!=man[m]['sha256'] or man[m]['deps']!=['V31CanonicalDispatch']:raise RuntimeError('source identity '+m)
  a=m+'Audit';af=P/'audit'/(a+'.lean');ao=LIB/(a+'.olean')
  af.write_text('import '+m+'\nopen ImbalancedChen\nopen P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast\nopen P2OriginalCompactPrimitive2DCheckedRows\nopen F031V31 F031V31Canonical\ntheorem '+a+'Exact : '+spec['type']+' := '+spec['declaration']+'\n#print axioms '+spec['declaration']+'\n#print axioms '+a+'Exact\n')
  print('START_RANGE',m,flush=True)
  stages={}
  for name,source,ob in [(m,f,obj),(a,af,ao)]:
   strict=R/(name+'.strict.log');kernel=R/(name+'.kernel.log')
   run(['/opt/lean/bin/lean',*opts,'--root='+str(source.parent),'-o',str(ob),str(source)],source.parent,env,strict)
   run(['/opt/lean/bin/leanchecker','-v',name],LIB,env,kernel)
   stages[name]=dict(strict_exit=0,kernel_exit=0,source_sha256=sha(source),object_sha256=sha(ob),strict_log_sha256=sha(strict),kernel_log_sha256=sha(kernel))
  ax={n:axioms(R/(a+'.strict.log'),n) for n in [spec['declaration'],a+'Exact']}
  check_lock()
  if sha(dispatch)!=dispatch_hash or d['object_sha256']!=sha(LIB/'V31CanonicalDispatch.olean'):raise RuntimeError('changed dispatch')
  if tool_hashes!={n:sha(pathlib.Path('/opt/lean/bin')/n) for n in tool_hashes}:raise RuntimeError('changed compiler')
  receipt=dict(status='PRODUCTION_RANGE_PASS',module=m,scope='CONCRETE_CANONICAL_RANGE',expected_type=spec['type'],declaration=spec['declaration'],range=[spec['lo'],spec['hi']],strict_exit=0,kernel_exit=0,source_sha256=sha(f),object_sha256=sha(obj),import_lock_sha256=lh,dispatch_receipt_sha256=sha(dispatch),dispatch_object_sha256=d['object_sha256'],compiler_sha256=tool_hashes,stages=stages,axioms=ax)
  (R/(m+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
  print('PRODUCTION_RANGE_PASS',json.dumps(receipt),flush=True)
if __name__=='__main__':main()
