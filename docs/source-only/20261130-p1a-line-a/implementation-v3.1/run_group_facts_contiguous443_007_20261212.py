"""Concrete GroupFacts tranche 02: exact frozen row-local + guarded adapters, no new mathematics."""
import pathlib,json,hashlib,re,os,subprocess,shutil
from audit.extend_historical_imports_v2 import closure
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
S=P/'src';L=P/'lib';A=P/'audit';R=P/'receipts'
C=P/'group-production-imports'
OLD=pathlib.Path('/workspace/f031-v31-allchunk-emitter.BZAVmK')
ALLOW={'propext','Classical.choice','Quot.sound'}
BATCHES=['V31Batch443_007']
PIN={'LOCKED_IMPORTS.json':'b51fb69672c2be5e4e73d5bcb46a8630d54731f7267bc7f4a3dfe72a4370632f','HISTORICAL_EXTENSION_LOCK.json':'ad25df52ff4f762ef17f3259f0da05a8cd1e76cf53906835d370ce7b0a36a199','ROW_LOCAL_IMPORT_LOCK.json':'a110d59cbad2bcd6b04e8fac0b43b5bf3d1dd47a07c0a72dc76afa109ba49fee','CANONICAL_INPUTS_PARENT_OBJECT_LOCK.json':'749f95b99c2a7af149183e9fe5adc8ec48b99c43b166e6c1e42bb94579ff58ce','PRODUCTION_ROW_LOCAL_SOURCE_MANIFEST.json':'8a296d992377f0e424c5c628a71b38a39f1f2f9789730043df36b66383a10ff7'}
ROOT_RECEIPT='1c062b3fafc298f30965b0cc80f7ae33dd0b7ac0a904efa23f253d8500c97ff8'
LOCAL_RECEIPTS={}
def req(v,m):
 if not v:raise RuntimeError(m)
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(2**20),b''):h.update(b)
 return h.hexdigest()
def run(cmd,cwd,env,log):
 with log.open('wb') as f:r=subprocess.run(cmd,cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=600)
 req(r.returncode==0,str(log)+'\n'+log.read_text(errors='replace')[-4000:])
def ax(log,n):
 m=re.findall(r"^'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*$",log.read_text(),re.M)
 req(len(m)==1,'missing axiom audit '+n);a={x.strip() for x in m[0].split(',') if x.strip()};req(a<=ALLOW,'forbidden axiom '+n+str(a));return sorted(a)
def main():
 for n,h in PIN.items():req(sha(A/n)==h,'pinned manifest '+n)
 req(sha(S/'ADAPTER_EMISSION_MANIFEST.json')=='707c54185b1b1feb1d774aaa7f64b861a89acc2c8e16b37c1cb26070b4ab8ac3','adapter manifest')
 req(sha(S/'BATCH_PLAN.json')=='c64ff5913a0a8d77ad8081df108d966e82c1c1db4715c2a36f38e4af60da5693','batch plan')
 req(sha(R/'V31CanonicalInputs.json')==ROOT_RECEIPT,'canonical receipt')
 root=json.loads((R/'V31CanonicalInputs.json').read_text())
 req(root['status']=='PRODUCTION_CANONICAL_INPUTS_PASS' and root['strict_exit']==root['kernel_exit']==0,'canonical root not accepted')
 tools={n:sha(pathlib.Path('/opt/lean/bin')/n) for n in ['lean','leanchecker']};req(tools==root['compiler_sha256'],'compiler mismatch')
 root_objects=json.loads((A/'CANONICAL_INPUTS_PARENT_OBJECT_LOCK.json').read_text())
 locks={}
 for n in ['LOCKED_IMPORTS.json','HISTORICAL_EXTENSION_LOCK.json','ROW_LOCAL_IMPORT_LOCK.json']:
  for k,v in json.loads((A/n).read_text()).items():
   if k in locks:req(v['sha256']==locks[k]['sha256'],'conflicting locked object '+k)
   else:locks[k]=v
 C.mkdir(exist_ok=True)
 for rel,v in locks.items():
  f=C/rel;t=pathlib.Path(v['target']);f.parent.mkdir(parents=True,exist_ok=True)
  if not f.is_symlink():req(not f.exists(),'unexpected combined file '+rel);f.symlink_to(t)
  req(f.resolve()==t.resolve(),'combined path mismatch '+rel)
 lockfile=A/'GROUP_PRODUCTION_IMPORT_LOCK.json';lh=sha(lockfile)
 req(lh=='e21457d2da132c3e0ab2dd1ea6e7d9f9f94228d653817fdc92bc4692b3fdb880' and json.loads(lockfile.read_text())==locks,'existing group lock mismatch')
 env=dict(os.environ,LEAN_PATH=f'{L}:{C}')
 opts=['-j1','-M8500','-DwarningAsError=true','-DmaxRecDepth=20000','-DmaxHeartbeats=4000000']
 local={};man={n['module']:n for n in json.loads((A/'PRODUCTION_ROW_LOCAL_SOURCE_MANIFEST.json').read_text())};orig_man=man.copy()
 plans={n['module']:n for n in json.loads((S/'BATCH_PLAN.json').read_text())}
 adapters={n['module']:n for n in json.loads((S/'ADAPTER_EMISSION_MANIFEST.json').read_text())}
 req(len(man)==len(plans)==len(adapters)==1426,'frozen batch count')
 # Frozen emitter's ordered singleton fallback; original manifest remains immutable.
 m=BATCHES[0];src=S/(m+'.lean')
 archive=A/'RowLocalFailedAttempt_bd2fdb59545a4335864a90023b45ddbf_443_007'
 fp=A/'ROW_LOCAL_FALLBACK_443_007.json'
 if fp.is_file():
  fallback=json.loads(fp.read_text())
  req(fallback['status']=='FROZEN_CONTIGUOUS_SPLIT_NOT_PROOF' and fallback['module']==m,'unexpected existing fallback')
  req(sha(archive/(m+'.lean'))==fallback['original_source_sha256'] and sha(archive/(m+'.local.strict.log'))==fallback['original_failed_log_sha256'] and sha(src)==fallback['source_sha256'],'existing fallback files mismatch')
 else:
  req(not archive.exists(),'failure archive already exists')
  original=src.read_bytes()
  req(hashlib.sha256(original).hexdigest()==man[m]['source_sha256'],'original 443_007 source identity')
  req(not (L/(m+'.olean')).exists() and not (L/(m+'LocalAudit.olean')).exists() and not (A/(m+'LocalAudit.lean')).exists() and not (R/(m+'.local.json')).exists() and not (R/(m+'.local.pending.json')).exists(),'partial object or accepted receipt')
  req(sha(A/'PRODUCTION_ROW_LOCAL_SOURCE_MANIFEST.json')==PIN['PRODUCTION_ROW_LOCAL_SOURCE_MANIFEST.json'],'changed original source manifest')
  fail=R/(m+'.local.strict.log');err=fail.read_text()
  req('did not reduce to' in err and 'rows.all (numericCheck (directIntegral t a) l)' in err,'not expected 443_007 reduction failure')
  archive.mkdir();(archive/src.name).write_bytes(original);fail.rename(archive/fail.name)
  target='theorem numeric_checked : rows.all (numericCheck (directIntegral t a) l)=true := by decide +kernel'
  text=original.decode();req(text.count(target)==1 and plans[m]['rows']==8,'frozen fallback shape')
  parts=[
   'def rowPart0 : List Row := (rows.drop 0).take 4',
   'theorem numeric_part0 : rowPart0.all (numericCheck (directIntegral t a) l)=true := by decide +kernel',
   'def rowPart1 : List Row := (rows.drop 4).take 4',
   'theorem numeric_part1 : rowPart1.all (numericCheck (directIntegral t a) l)=true := by decide +kernel',
   'theorem numeric_parts_identity : rowPart0 ++ rowPart1 = rows := by rfl',
   'theorem numeric_checked : rows.all (numericCheck (directIntegral t a) l)=true := by',
   '  rw [← numeric_parts_identity]',
   '  simp only [List.all_append, numeric_part0, numeric_part1, Bool.and_self]'
  ]
  new=text.replace(target,'\n'.join(parts));src.write_text(new)
  fallback=dict(status='FROZEN_CONTIGUOUS_SPLIT_NOT_PROOF',module=m,failed_task='bd2fdb59545a4335864a90023b45ddbf',original_source_sha256=man[m]['source_sha256'],source_sha256=sha(src),original_failed_log_sha256=sha(archive/(m+'.local.strict.log')),original_manifest_sha256=PIN['PRODUCTION_ROW_LOCAL_SOURCE_MANIFEST.json'],row_count=8,subdivision=[4,4],charge=plans[m]['charge'],source_slice=plans[m]['source_slice'],changed_proof=target,exact_replacement='\n'.join(parts))
  fp.write_text(json.dumps(fallback,indent=2)+'\n')
 fh=sha(fp);man[m]=dict(man[m],source_sha256=sha(src))
 print('ROW_LOCAL_FROZEN_CONTIGUOUS_SPLIT',json.dumps(fallback),flush=True)

 for m in BATCHES:
  p=plans[m];q=adapters[m+'Accepted'];fp=A/'ROW_LOCAL_FALLBACK_443_007.json'
  req(not (R/(m+'.local.json')).exists() and not (R/(m+'Accepted.json')).exists(),'existing receipt '+m)
  if fp.is_file():
   fb=json.loads(fp.read_text())
   req(fb['status']=='FROZEN_CONTIGUOUS_SPLIT_NOT_PROOF' and fb['module']==m and fb['original_source_sha256']==orig_man[m]['source_sha256'] and fb['source_sha256']==sha(S/(m+'.lean')),'existing fallback provenance '+m)
   req(fb['charge']==p['charge'] and fb['source_slice']==p['source_slice'],'fallback changed frozen demand '+m)
  else:
   req(sha(S/(m+'.lean'))==man[m]['source_sha256'],'original source mismatch '+m)
  req(q['deps']==[m,'V31CanonicalInputs','CompactGuardedCatalog'] and q['charge']==p['charge']==man[m]['charge'] and sha(S/(m+'Accepted.lean'))==q['sha256'],'frozen batch contract '+m)
 def verify():
  req(sha(lockfile)==lh and sha(R/'V31CanonicalInputs.json')==ROOT_RECEIPT,'changed root/lock receipt')
  fm=fallback['module']
  req(fm==BATCHES[0] and sha(fp)==fh and sha(archive/(fm+'.lean'))==fallback['original_source_sha256'] and sha(S/(fm+'.lean'))==fallback['source_sha256'] and sha(A/'PRODUCTION_ROW_LOCAL_SOURCE_MANIFEST.json')==fallback['original_manifest_sha256'],'changed fallback provenance')
  original=(archive/(fm+'.lean')).read_text()
  req(original.count(fallback['changed_proof'])==1 and original.replace(fallback['changed_proof'],fallback['exact_replacement'])==(S/(fm+'.lean')).read_text(),'fallback source difference outside declared proof replacement')
  req(fallback['original_source_sha256']==orig_man[fm]['source_sha256'] and fallback['subdivision']==[4,4] and fallback['row_count']==plans[fm]['rows']==8 and fallback['charge']==plans[fm]['charge'] and fallback['source_slice']==plans[fm]['source_slice'],'fallback contract changed')
  req(sha(archive/(fm+'.local.strict.log'))==fallback['original_failed_log_sha256'],'changed original failure log')
  for k,v in locks.items():
   f=C/k;req(f.resolve()==pathlib.Path(v['target']).resolve() and sha(f)==v['sha256'],'locked import '+k)
  for k,h in root_objects.items():req(sha(L/k)==h,'canonical dependency '+k)
  for n,v in root['stages'].items():
   src=(S if n=='V31CanonicalInputs' else A)/(n+'.lean')
   req(sha(src)==v['source_sha256'] and sha(L/(n+'.olean'))==v['object_sha256'] and sha(R/(n+'.strict.log'))==v['strict_log_sha256'] and sha(R/(n+'.kernel.log'))==v['kernel_log_sha256'],'root stage '+n)
  for m,r in local.items():
   req(sha(R/(m+'.local.pending.json'))==LOCAL_RECEIPTS[m] and sha(S/(m+'.lean'))==r['source_sha256'] and sha(L/(m+'.olean'))==r['object_sha256'],'changed local '+m)
   for suffix,h in r['reused_object_family'].items():req(sha(L/(m+suffix))==h,'changed sidecar '+m)
   for k,f in [('strict_log_sha256',R/(m+'.local.strict.log')),('kernel_log_sha256',R/(m+'.local.kernel.log')),('audit_source_sha256',A/(m+'LocalAudit.lean')),('audit_object_sha256',L/(m+'LocalAudit.olean')),('audit_strict_log_sha256',R/(m+'LocalAudit.strict.log')),('audit_kernel_log_sha256',R/(m+'LocalAudit.kernel.log'))]:req(sha(f)==r[k],'changed local audit '+m+' '+k)
  req(tools=={n:sha(pathlib.Path('/opt/lean/bin')/n) for n in tools},'changed compiler')
 verify()
 expected={k[:-6].replace('/','.'):pathlib.Path(v['target']).resolve() for k,v in locks.items() if k.endswith('.olean')}
 expected.update({k[:-6]:(L/k).resolve() for k in root_objects if k.endswith('.olean')})
 expected['V31CanonicalInputs']=(L/'V31CanonicalInputs.olean').resolve()
 # Local nodes are added only after successful checks.
 def live_check(imports,label):
  live=closure(env['LEAN_PATH'],imports,label)
  req(all(n in expected and expected[n]==f for n,f in live.items()),'unlocked or shadowed live imports '+str([n for n,f in live.items() if expected.get(n)!=f][:20]))
  return live
 def compile(n,s):
  o=L/(n+'.olean');req(not o.exists(),'existing object, inspect '+n)
  strict=R/(n+'.strict.log');kernel=R/(n+'.kernel.log')
  print('START_GROUP_STAGE',n,flush=True)
  run(['/opt/lean/bin/lean',*opts,'--root='+str(s.parent),'-o',str(o),str(s)],s.parent,env,strict)
  run(['/opt/lean/bin/leanchecker','-v',n],L,env,kernel)
  return dict(strict_exit=0,kernel_exit=0,source_sha256=sha(s),object_sha256=sha(o),strict_log_sha256=sha(strict),kernel_log_sha256=sha(kernel))
 # Reuse previously accepted guarded catalog, no recompile.
 cat='CompactGuardedCatalog';cat_src=OLD/'src'/(cat+'.lean')
 prior=json.loads((R/'V31Batch229_000Accepted.json').read_text())
 req(prior['status']=='PRODUCTION_GROUP_FACTS_PASS' and prior['strict_exit']==prior['kernel_exit']==0 and prior['canonical_inputs_receipt_sha256']==ROOT_RECEIPT and prior['import_lock_sha256']==lh and prior['compiler_sha256']==tools,'catalog receipt provenance')
 cat_st=prior['catalog_stage'];cat_ax=prior['catalog_axioms']
 data=cat_src.read_bytes();req(hashlib.sha1(('blob '+str(len(data))+'\0').encode()+data).hexdigest()=='f8e84ec9dbb4e2e55a07fe65f0968265538359e0','catalog frozen source')
 req(cat_st['strict_exit']==cat_st['kernel_exit']==0 and sha(cat_src)==cat_st['source_sha256'] and sha(L/(cat+'.olean'))==cat_st['object_sha256'] and sha(R/(cat+'.strict.log'))==cat_st['strict_log_sha256'] and sha(R/(cat+'.kernel.log'))==cat_st['kernel_log_sha256'] and all(set(v)<=ALLOW for v in cat_ax.values()),'catalog stage identity')
 expected[cat]=(L/(cat+'.olean')).resolve()
 live=live_check(['V31CanonicalInputs',cat,'DirectProviderCore','SourceBinding','GuardedReaderBinding','CanonicalRootContract','ImbalancedChen.P4AOriginalCompactConcretePartition'],'GroupProductionTranche07Contiguous443007ParentClosure')
 print('GROUP_PARENT_CLOSURE_PASS',len(live),len(BATCHES),lh,flush=True)
 def local_compile(m):
  ns='F031'+m;p=plans[m];src=S/(m+'.lean');o=L/(m+'.olean')
  req(sha(src)==man[m]['source_sha256'],'local source '+m)
  req(not o.exists(),'existing local object: inspect '+m)
  strict=R/(m+'.local.strict.log');kernel=R/(m+'.local.kernel.log')
  print('START_ROW_LOCAL',m,flush=True)
  run(['/opt/lean/bin/lean',*opts,'--root='+str(S),'-o',str(o),str(src)],S,env,strict)
  run(['/opt/lean/bin/leanchecker','-v',m],L,env,kernel)
  name=m+'LocalAudit';af=A/(name+'.lean');ao=L/(name+'.olean')
  req(not af.exists() and not ao.exists(),'existing local audit '+m)
  types={'source_checked':f'sourceCheck {ns}.entries {ns}.source=true','source_bound':f'{ns}.rows.map Row.rect={ns}.source.map toRect','sum_checked':f'({ns}.rows.map Row.upper).sum=({p["charge"]} : ℤ)','logs_checked':f'{ns}.logs.all (fun e => checkLog e.1 e.2)=true','geometry_checked':f'{ns}.rows.all (geometryCheck {ns}.l)=true','numeric_checked':f'{ns}.rows.all (numericCheck (directIntegral {ns}.t {ns}.a) {ns}.l)=true'}
  ss=['import '+m,'open ImbalancedChen','open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast','open P2OriginalCompactPrimitive2DCheckedRows P2OriginalCompactPrimitive2DQuery','open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf','open P2OriginalCompactOriginalCertificateAcceptance','open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition','open Certificates.P2HistoricQ80DefectLookup','open F031V31',f'namespace {name}',f'theorem exactSource : {ns}.source = {p["source_slice"]} := rfl']
  for k,t in types.items():ss.extend([f'theorem exact_{k} : {t} := {ns}.{k}',f'#print axioms {ns}.{k}'])
  for k in range(2):ss.extend([f'theorem exact_numeric_part{k} : {ns}.rowPart{k}.all (numericCheck (directIntegral {ns}.t {ns}.a) {ns}.l)=true := {ns}.numeric_part{k}',f'#print axioms {ns}.numeric_part{k}'])
  ss.extend([f'theorem exact_parts_identity : '+ ' ++ '.join(ns+'.rowPart'+str(k) for k in range(2))+' = '+ns+'.rows := '+ns+'.numeric_parts_identity',f'#print axioms {ns}.numeric_parts_identity'])
  af.write_text('\n'.join(ss+['end '+name,'']))
  ast=compile(name,af)
  al=R/(name+'.strict.log');ak=R/(name+'.kernel.log')
  axes={ns+'.'+k:ax(al,ns+'.'+k) for k in list(types)+[f'numeric_part{k}' for k in range(2)]+['numeric_parts_identity']}
  family={suffix:sha(L/(m+suffix)) for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig'] if (L/(m+suffix)).is_file()}
  rec=dict(status='PRODUCTION_ROW_LOCAL_PASS',module=m,scope='LOCAL_CHECKS_ONLY',source_sha256=sha(src),object_sha256=sha(o),strict_exit=0,kernel_exit=0,reused_object=False,reused_object_family=family,strict_log_sha256=sha(strict),kernel_log_sha256=sha(kernel),audit_source_sha256=sha(af),audit_object_sha256=sha(ao),audit_strict_log_sha256=sha(al),audit_kernel_log_sha256=sha(ak),import_lock_sha256=lh,compiler_sha256=tools,expected_types=types,axioms=axes,groupFacts_accepted=False)
  rec['fallback']=fallback;rec['fallback_record_sha256']=fh
  expected[m]=o.resolve()
  live_check([m],m+'RowLocalLiveClosure')
  req(sha(src)==man[m]['source_sha256'],'changed local source')
  # Candidate receipt stored separately until full tranche lock verification.
  rp=R/(m+'.local.pending.json');req(not rp.exists(),'duplicate local candidate')
  rp.write_text(json.dumps(rec,indent=2)+'\n');LOCAL_RECEIPTS[m]=sha(rp);local[m]=rec
  print('ROW_LOCAL_CHECKS_PASS_PENDING_FINAL_LOCK',m,flush=True)
 results=[]
 for m in BATCHES:
  local_compile(m)
  n=m+'Accepted';ns='F031'+m;out=ns+'Accepted';q=adapters[n];p=plans[m]
  s=S/(n+'.lean');req(sha(s)==q['sha256'],'adapter source '+n)
  st=compile(n,s);expected[n]=(L/(n+'.olean')).resolve()
  a=n+'ProductionAudit';af=A/(a+'.lean');req(not af.exists(),'existing audit '+a)
  types={'tableChecked':f'{ns}.tableValues.all (tableKeyGuarded canonicalT)=true','prefixChecked':f'{ns}.prefixValues.all (prefixKeyGuarded canonicalA)=true','facts':f'GroupFacts {ns}.rows ({ns}.source.map toRect) ({p["charge"]} : ℤ)'}
  lines=['import '+n,'open ImbalancedChen','open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast','open P2OriginalCompactPrimitive2DCheckedRows','open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf','open P2OriginalCompactOriginalCertificateAcceptance','open P4AOriginalCompactIntegerPartition','open F031V31 F031V31Canonical',f'namespace {a}']
  for k,t in types.items():lines += [f'theorem exact_{k} : {t} := {out}.{k}',f'#print axioms {out}.{k}',f'#print axioms exact_{k}']
  af.write_text('\n'.join(lines+['end '+a,'']))
  ast=compile(a,af)
  axes={k:ax(R/(a+'.strict.log'),k) for k in [out+'.'+k for k in types]+[a+'.exact_'+k for k in types]}
  results.append(dict(status='PRODUCTION_GROUP_FACTS_PASS',module=n,scope='CONCRETE_UNCONDITIONAL_GROUP_FACTS',local_module=m,local_receipt_sha256=LOCAL_RECEIPTS[m],canonical_inputs_receipt_sha256=ROOT_RECEIPT,expected_types=types,source_sha256=st['source_sha256'],object_sha256=st['object_sha256'],strict_exit=0,kernel_exit=0,compiler_sha256=tools,import_lock_sha256=lh,catalog_stage=cat_st,catalog_axioms=cat_ax,stages={n:st,a:ast},axioms=axes,charge=p['charge'],formula_accepted=False))
  print('GROUP_STAGE_CHECKS_PASS_PENDING_FINAL_LOCK',n,flush=True)
 all_live=live_check([x['module'] for x in results],'GroupProductionTranche07Contiguous443007LiveClosure')
 verify()
 req(sha(cat_src)==cat_st['source_sha256'] and sha(L/(cat+'.olean'))==cat_st['object_sha256'],'changed catalog')
 for r in results:
  for n,v in r['stages'].items():
   s=(S if n==r['module'] else A)/(n+'.lean')
   req(sha(s)==v['source_sha256'] and sha(L/(n+'.olean'))==v['object_sha256'] and sha(R/(n+'.strict.log'))==v['strict_log_sha256'] and sha(R/(n+'.kernel.log'))==v['kernel_log_sha256'],'changed stage '+n)
 for m,r in local.items():
  f=R/(m+'.local.json');req(not f.exists(),'duplicate local receipt');(R/(m+'.local.pending.json')).replace(f);print('PRODUCTION_ROW_LOCAL_PASS',json.dumps(r),flush=True)
 for r in results:
  r['live_closure_modules']=len(all_live);r['live_closure_log_sha256']=sha(A/'GroupProductionTranche07Contiguous443007LiveClosure.log')
  f=R/(r['module']+'.json');req(not f.exists(),'duplicate receipt');tmp=f.with_suffix('.json.tmp');tmp.write_text(json.dumps(r,indent=2)+'\n');tmp.replace(f)
  print('PRODUCTION_GROUP_FACTS_PASS',json.dumps(r),flush=True)
if __name__=='__main__':main()
