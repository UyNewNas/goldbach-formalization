"""F031 V3.1 concrete CanonicalInputs gate. No mathematical design changes."""
import pathlib,json,hashlib,re,os,subprocess
from audit.extend_historical_imports_v2 import closure
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
S=P/'src';L=P/'lib';R=P/'receipts';A=P/'audit'
BASE=A/'LOCKED_IMPORTS.json';EXTRA=A/'HISTORICAL_EXTENSION_LOCK.json'
COMBINED=P/'historical-combined-imports'
ALLOW={'propext','Classical.choice','Quot.sound'}
ROOT=json.loads("{\"module\":\"V31CanonicalInputs\",\"declaration\":\"F031V31Canonical.canonicalInputs\",\"type\":\"CanonicalInputs canonicalT canonicalA\",\"range\":\"ROOT\",\"source_sha256\":\"5048d12c31789d4a945e2b2c5b716682131b50eca7ccdb3a1cf2a3f8edad0342\",\"deps\":[\"V31CanonicalH_0000_0099\",\"V31CanonicalT_0099_1280\",\"V31CanonicalA_0000_1280\",\"V31CanonicalJ_0000_1279\",\"V31CanonicalTS_0000_1280\",\"V31CanonicalAS_0000_1280\"]}")
FROZEN_RANGE_DIGEST='c06031ae77554dd4115284d2d26bbebfea1e03cddf162c8fa3c1c1c7a595b99b'
FROZEN_TYPE_PLAN_BLOB='776c99c0d72566943ff0d2e767d7fbe7908c09bc'
def req(v,msg):
 if not v:raise RuntimeError(msg)
def sha(f):
 h=hashlib.sha256()
 with f.open('rb') as r:
  for b in iter(lambda:r.read(2**20),b''):h.update(b)
 return h.hexdigest()
def digest(rows):
 return hashlib.sha256(json.dumps(rows,separators=(',',':'),ensure_ascii=False).encode()).hexdigest()
def run(cmd,cwd,env,log):
 with log.open('wb') as f:r=subprocess.run(cmd,cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=600)
 req(r.returncode==0,str(log)+'\n'+log.read_text(errors='replace')[-4000:])
def axioms(log,name):
 m=re.findall(r"^'"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*$",log.read_text(),re.M)
 req(len(m)==1,'missing axiom audit '+name)
 a={x.strip() for x in m[0].split(',') if x.strip()}
 req(a<=ALLOW,'forbidden axiom '+name+str(a));return sorted(a)
def main():
 name=ROOT['module'];src=S/(name+'.lean');obj=L/(name+'.olean')
 req(not obj.exists() and not (R/(name+'.json')).exists(),'existing root object: inspect before any retry')
 req(sha(src)==ROOT['source_sha256'],'frozen root source mismatch')
 lh=sha(BASE);eh=sha(EXTRA)
 base=json.loads(BASE.read_text());extra=json.loads(EXTRA.read_text())
 for k in set(base)&set(extra):req(base[k]['sha256']==extra[k]['sha256'],'lock conflict '+k)
 lock={**base,**extra};tools={n:sha(pathlib.Path('/opt/lean/bin')/n) for n in ['lean','leanchecker']}
 man={x['module']:x for x in json.loads((S/'CANONICAL_EMISSION_MANIFEST.json').read_text())}
 req(len(man)==878 and man[name]['sha256']==ROOT['source_sha256'] and man[name]['deps']==ROOT['deps'],'manifest root mismatch')
 def ext_check():
  req(sha(BASE)==lh and sha(EXTRA)==eh,'changed import lock')
  for rel,v in lock.items():
   f=COMBINED/rel
   req(f.resolve()==pathlib.Path(v['target']).resolve() and sha(f)==v['sha256'],'changed external file '+rel)
  for rel,v in base.items():req(sha(P/'locked-imports'/rel)==v['sha256'],'base import changed '+rel)
 def read_receipt(n):return json.loads((R/(n+'.json')).read_text())
 def parent(n,r):return dict(receipt_sha256=sha(R/(n+'.json')),object_sha256=r['object_sha256'])
 def page_check(n,r):
  req(r['module']==n and r['strict_exit']==r['kernel_exit']==0 and r['import_lock_sha256']==lh,'page/dispatch receipt '+n)
  req(r['source_sha256']==man[n]['sha256']==sha(S/(n+'.lean')),'page/dispatch source '+n)
  for k,f in [('object_sha256',L/(n+'.olean')),('strict_log_sha256',R/(n+'.strict.log')),('kernel_log_sha256',R/(n+'.kernel.log'))]:req(sha(f)==r[k],'page/dispatch hash '+n+' '+k)
 pages={}
 for i in range(80):
  n=f'V31CanonicalData{i:02}';r=read_receipt(n);req(r['scope']=='PRODUCTION_FULL_LITERAL_PAGE_ONLY','page scope '+n);page_check(n,r);pages[n]=parent(n,r)
 dn='V31CanonicalDispatch';d=read_receipt(dn);page_check(dn,d);req(d['scope']=='PRODUCTION_FULL_CANONICAL_DISPATCH_ONLY' and d['parents']==pages,'dispatch parent mismatch')
 dp=parent(dn,d)
 recs={}
 for f in R.glob('*.json'):
  r=json.loads(f.read_text())
  if r.get('status')=='PRODUCTION_RANGE_PASS':
   req(f.stem==r['module'] and r['module'] not in recs,'duplicate/misnamed range receipt')
   recs[r['module']]=r
 req(len(recs)==796,'expected 796 distinct range receipts')
 expected_rows=[]
 for n,r in sorted(recs.items()):
  lo,hi=r['range'];k=re.fullmatch(r'V31Canonical(H|T|A|J|TS|AS)_\d+_\d+',n)
  req(k is not None,'range module name '+n)
  expected_rows.append([n,r['declaration'],r['expected_type'],r['source_sha256'],man[n]['deps'],k[1],lo,hi])
 req(digest(expected_rows)==FROZEN_RANGE_DIGEST,'actual range contracts differ from independent frozen type plan')
 print('FROZEN_RANGE_CONTRACTS_PASS',len(expected_rows),FROZEN_RANGE_DIGEST,flush=True)
 parents={n:parent(n,r) for n,r in recs.items()}
 def verify_range():
  for n,r in sorted(recs.items()):
   deps=man[n]['deps']
   req(r['scope']=='CONCRETE_CANONICAL_RANGE' and r['strict_exit']==r['kernel_exit']==0 and r['compiler_sha256']==tools and r['import_lock_sha256']==lh and r['dispatch_receipt_sha256']==dp['receipt_sha256'] and r['dispatch_object_sha256']==dp['object_sha256'],'range identity '+n)
   req(r['source_sha256']==man[n]['sha256']==sha(S/(n+'.lean')) and sha(L/(n+'.olean'))==r['object_sha256'] and parent(n,r)==parents[n],'range source/object/receipt '+n)
   req(set(r['stages'])=={n,n+'Audit'} and len(r['axioms'])==2 and all(set(a)<=ALLOW for a in r['axioms'].values()),'range audit '+n)
   for stage,v in r['stages'].items():
    f=(S if stage==n else A)/(stage+'.lean')
    req(v['strict_exit']==v['kernel_exit']==0 and sha(f)==v['source_sha256'] and sha(L/(stage+'.olean'))==v['object_sha256'] and sha(R/(stage+'.strict.log'))==v['strict_log_sha256'] and sha(R/(stage+'.kernel.log'))==v['kernel_log_sha256'],'range stage '+stage)
   pr={}
   for x in deps:
    if x==dn:pr[x]=dp
    elif x in parents:pr[x]=parents[x]
    else:
     req(x in ['HistoricalTransport','Block0071','TableBatch0098b'] and r.get('historical_extension_sha256')==eh,'unknown historical supplier '+x)
     pr[x]=dict(import_lock_sha256=eh,object_sha256=lock[x+'.olean']['sha256'])
   if 'parents' in r:req(r['parents']==pr,'range parents '+n)
   else:req(deps==[dn],'missing nonleaf parents '+n)
   if n.startswith('V31CanonicalH_'):req(r.get('historical_extension_sha256')==eh,'historical receipt '+n)
 def inventory(names):
  out={}
  for n in sorted(names):
   for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig']:
    f=L/(n+suffix)
    if f.is_file():out[n+suffix]=sha(f)
  return out
 names=set(recs)|set(pages)|{dn}
 req(set(man)==names|{name},'manifest coverage')
 expected={rel[:-6].replace('/','.'):pathlib.Path(v['target']).resolve() for rel,v in lock.items() if rel.endswith('.olean')}
 for n in names:
  req(n not in expected,'local module shadows external '+n);expected[n]=(L/(n+'.olean')).resolve()
 ext_check();verify_range();files=inventory(names);req(sum(k.endswith('.olean') for k in files)==877,'missing main generated objects')
 path=f'{L}:{COMBINED}';env=dict(os.environ,LEAN_PATH=path)
 live=closure(path,ROOT['deps'],'CanonicalInputsParentLiveClosure')
 req(live==expected,'live closure differs: extra='+str(sorted(set(live)-set(expected))[:30])+' missing='+str(sorted(set(expected)-set(live))[:30])+' path mismatch='+str([n for n in set(live)&set(expected) if live[n]!=expected[n]][:30]))
 print('CANONICAL_PARENT_CLOSURE_PASS',len(recs),len(live),len(files),flush=True)
 a=name+'ProductionAudit';af=A/(a+'.lean');ao=L/(a+'.olean')
 req(not af.exists() and not ao.exists(),'existing audit: inspect')
 af.write_text('import '+name+'\nopen ImbalancedChen\nopen P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast\nopen P2OriginalCompactPrimitive2DCheckedRows\nopen F031V31 F031V31Canonical\ntheorem canonicalInputsProductionExact : '+ROOT['type']+' := '+ROOT['declaration']+'\ntheorem canonicalZeroProductionExact : (canonicalA 0)[0]?=some (0,0) := F031V31Canonical.zero\n#check F031V31Canonical.readers\n#print axioms '+ROOT['declaration']+'\n#print axioms F031V31Canonical.zero\n#print axioms F031V31Canonical.readers\n#print axioms canonicalInputsProductionExact\n#print axioms canonicalZeroProductionExact\n')
 opts=['-j1','-M8500','-DwarningAsError=true','-DmaxRecDepth=20000','-DmaxHeartbeats=4000000']
 stages={}
 for n,f,o in [(name,src,obj),(a,af,ao)]:
  print('START_CANONICAL_ROOT_STAGE',n,flush=True)
  strict=R/(n+'.strict.log');kernel=R/(n+'.kernel.log')
  run(['/opt/lean/bin/lean',*opts,'--root='+str(f.parent),'-o',str(o),str(f)],f.parent,env,strict)
  run(['/opt/lean/bin/leanchecker','-v',n],L,env,kernel)
  stages[n]=dict(strict_exit=0,kernel_exit=0,source_sha256=sha(f),object_sha256=sha(o),strict_log_sha256=sha(strict),kernel_log_sha256=sha(kernel))
 ax={n:axioms(R/(a+'.strict.log'),n) for n in [ROOT['declaration'],'F031V31Canonical.zero','F031V31Canonical.readers','canonicalInputsProductionExact','canonicalZeroProductionExact']}
 root_live=closure(path,[name],'CanonicalInputsRootLiveClosure')
 req(root_live=={**expected,name:obj.resolve()},'root live closure changed')
 ext_check();verify_range()
 req(inventory(names)==files and sha(src)==ROOT['source_sha256'] and tools=={n:sha(pathlib.Path('/opt/lean/bin')/n) for n in tools},'changed inputs/compiler')
 for n,r in pages.items():req(parent(n,read_receipt(n))==r and sha(L/(n+'.olean'))==r['object_sha256'],'changed page '+n)
 req(parent(dn,read_receipt(dn))==dp and sha(L/(dn+'.olean'))==dp['object_sha256'],'changed dispatch')
 inv=A/'CANONICAL_INPUTS_PARENT_OBJECT_LOCK.json'
 req(not inv.exists(),'existing root dependency lock')
 inv.write_text(json.dumps(files,sort_keys=True,separators=(',',':'))+'\n')
 rec=dict(status='PRODUCTION_CANONICAL_INPUTS_PASS',module=name,scope='CONCRETE_UNCONDITIONAL_CANONICAL_INPUTS_ONLY',declaration=ROOT['declaration'],expected_type=ROOT['type'],strict_exit=0,kernel_exit=0,source_sha256=sha(src),object_sha256=sha(obj),compiler_sha256=tools,import_lock_sha256=lh,historical_extension_sha256=eh,range_contract_digest=FROZEN_RANGE_DIGEST,type_plan_blob=FROZEN_TYPE_PLAN_BLOB,range_count=len(recs),parents={x:parents[x] for x in ROOT['deps']},dispatch_receipt_sha256=dp['receipt_sha256'],parent_object_lock_sha256=sha(inv),root_live_closure_log_sha256=sha(A/'CanonicalInputsRootLiveClosure.log'),live_import_modules=len(root_live),stages=stages,axioms=ax,formula_accepted=False)
 tmp=R/(name+'.json.tmp');tmp.write_text(json.dumps(rec,indent=2)+'\n');tmp.replace(R/(name+'.json'));print('PRODUCTION_CANONICAL_INPUTS_PASS',json.dumps(rec),flush=True)
if __name__=='__main__':main()
