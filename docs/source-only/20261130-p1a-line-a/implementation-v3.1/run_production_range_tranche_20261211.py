"""Production range leaves and joins; frozen source/type plan, exact parent receipts.
No new mathematics, no recompiling an accepted object."""
import pathlib,json,hashlib,re,os,subprocess
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
SRC=P/'src';LIB=P/'lib';R=P/'receipts';LOCK=P/'audit/LOCKED_IMPORTS.json'
ALLOW={'propext','Classical.choice','Quot.sound'}
def sha(f):
 h=hashlib.sha256()
 with f.open('rb') as r:
  for b in iter(lambda:r.read(2**20),b''):h.update(b)
 return h.hexdigest()
def require(ok,msg):
 if not ok:raise RuntimeError(msg)
def check_lock():
 for rel,v in json.loads(LOCK.read_text()).items():
  f=P/'locked-imports'/rel
  require(f.resolve()==pathlib.Path(v['target']).resolve() and sha(f)==v['sha256'],'import identity '+rel)
def run(cmd,cwd,env,log):
 with log.open('wb') as f:
  r=subprocess.run(cmd,cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=240)
 if r.returncode:raise RuntimeError(str(log)+'\n'+log.read_text(errors='replace')[-4000:])
def axioms(log,name):
 m=re.findall(r"^'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*$",log.read_text(),re.M)
 require(len(m)==1,'missing axiom audit '+name)
 a={x.strip() for x in m[0].split(',') if x.strip()}
 require(a<=ALLOW,'forbidden axiom '+name+str(a))
 return sorted(a)
def main():
 check_lock();lh=sha(LOCK)
 man={x['module']:x for x in json.loads((SRC/'CANONICAL_EMISSION_MANIFEST.json').read_text())}
 dispatch=R/'V31CanonicalDispatch.json';d=json.loads(dispatch.read_text());dh=sha(dispatch)
 require(d['scope']=='PRODUCTION_FULL_CANONICAL_DISPATCH_ONLY' and d['strict_exit']==d['kernel_exit']==0 and d['import_lock_sha256']==lh and d['source_sha256']==man[d['module']]['sha256'] and d['object_sha256']==sha(LIB/'V31CanonicalDispatch.olean'),'dispatch identity')
 require(len(d['parents'])==80,'dispatch parent count')
 for n,v in d['parents'].items():
  require(sha(R/(n+'.json'))==v['receipt_sha256'] and sha(LIB/(n+'.olean'))==v['object_sha256'],'page identity '+n)
 specs=json.loads((P/'audit/THIRD_RANGE_PROOF_PLAN.json').read_text())
 allspec={x['module']:x for x in specs['contracts']}
 env=dict(os.environ,LEAN_PATH=str(LIB)+':'+str(P/'locked-imports'))
 opts=['-j1','-M8500','-DwarningAsError=true','-DmaxRecDepth=20000','-DmaxHeartbeats=4000000']
 tools={n:sha(pathlib.Path('/opt/lean/bin')/n) for n in ['lean','leanchecker']}
 def parent(n):
  if n=='V31CanonicalDispatch':
   require(sha(dispatch)==dh and sha(LIB/(n+'.olean'))==d['object_sha256'],'changed dispatch')
   return dict(receipt_sha256=dh,object_sha256=d['object_sha256'])
  spec=allspec[n];rp=R/(n+'.json');r=json.loads(rp.read_text())
  require(r['status']=='PRODUCTION_RANGE_PASS' and r['strict_exit']==r['kernel_exit']==0 and r['import_lock_sha256']==lh and r['dispatch_receipt_sha256']==dh and r['source_sha256']==spec['source_sha256'] and r['expected_type']==spec['type'] and r['object_sha256']==sha(LIB/(n+'.olean')) and sha(SRC/(n+'.lean'))==spec['source_sha256'],'parent identity '+n)
  require(r['compiler_sha256']==tools and all(set(a)<=ALLOW for a in r['axioms'].values()),'parent audit '+n)
  for stage,v in r['stages'].items():
   require(v['strict_exit']==v['kernel_exit']==0 and sha(LIB/(stage+'.olean'))==v['object_sha256'] and sha(R/(stage+'.strict.log'))==v['strict_log_sha256'] and sha(R/(stage+'.kernel.log'))==v['kernel_log_sha256'],'parent stage '+stage)
  parents={x:parent(x) for x in spec['deps']}
  if 'parents' in r:require(parents==r['parents'],'stale parent receipts '+n)
  else:require(spec['deps']==['V31CanonicalDispatch'],'missing join parent receipts '+n)
  return dict(receipt_sha256=sha(rp),object_sha256=r['object_sha256'])
 for m in specs['execute']:
  spec=allspec[m];f=SRC/(m+'.lean');obj=LIB/(m+'.olean')
  require(spec['source_sha256']==man[m]['sha256']==sha(f) and spec['deps']==man[m]['deps'],'source identity '+m)
  require(all(n.startswith('V31Canonical') for n in spec['deps']),'unexpected external supplier '+m)
  if (R/(m+'.json')).exists():
   parent(m);print('REUSE_RANGE',m,flush=True);continue
  parents={n:parent(n) for n in spec['deps']}
  a=m+'Audit';af=P/'audit'/(a+'.lean');ao=LIB/(a+'.olean')
  af.write_text('import '+m+'\nopen ImbalancedChen\nopen P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast\nopen P2OriginalCompactPrimitive2DCheckedRows\nopen F031V31 F031V31Canonical\ntheorem '+a+'Exact : '+spec['type']+' := '+spec['declaration']+'\n#print axioms '+spec['declaration']+'\n#print axioms '+a+'Exact\n')
  print('START_RANGE',m,flush=True);stages={}
  for name,source,ob in [(m,f,obj),(a,af,ao)]:
   strict=R/(name+'.strict.log');kernel=R/(name+'.kernel.log')
   run(['/opt/lean/bin/lean',*opts,'--root='+str(source.parent),'-o',str(ob),str(source)],source.parent,env,strict)
   run(['/opt/lean/bin/leanchecker','-v',name],LIB,env,kernel)
   stages[name]=dict(strict_exit=0,kernel_exit=0,source_sha256=sha(source),object_sha256=sha(ob),strict_log_sha256=sha(strict),kernel_log_sha256=sha(kernel))
  ax={n:axioms(R/(a+'.strict.log'),n) for n in [spec['declaration'],a+'Exact']}
  check_lock()
  require(parents=={n:parent(n) for n in spec['deps']} and sha(f)==spec['source_sha256'],'changed dependency '+m)
  require(tools=={n:sha(pathlib.Path('/opt/lean/bin')/n) for n in tools},'changed compiler')
  receipt=dict(status='PRODUCTION_RANGE_PASS',module=m,scope='CONCRETE_CANONICAL_RANGE',expected_type=spec['type'],declaration=spec['declaration'],range=[spec['lo'],spec['hi']],strict_exit=0,kernel_exit=0,source_sha256=sha(f),object_sha256=sha(obj),import_lock_sha256=lh,dispatch_receipt_sha256=dh,dispatch_object_sha256=d['object_sha256'],compiler_sha256=tools,parents=parents,stages=stages,axioms=ax)
  tmp=R/(m+'.json.tmp');tmp.write_text(json.dumps(receipt,indent=2)+'\n');tmp.replace(R/(m+'.json'))
  print('PRODUCTION_RANGE_PASS',json.dumps(receipt),flush=True)
if __name__=='__main__':main()
