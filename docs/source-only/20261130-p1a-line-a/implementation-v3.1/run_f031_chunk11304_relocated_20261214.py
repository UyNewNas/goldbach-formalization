"""F031 V3.1: isolated concrete chunk 11304 acceptance; frozen source only."""
import hashlib,json,pathlib,os,subprocess,re,sys,importlib.util
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
S=P/'src'; A=P/'audit'; R=P/'receipts'; L=P/'lib'; C=P/'group-production-imports-relocated-20261214'
NAME='V31RowChunk11304'
PIN={A/'F031_RELOCATED_IMPORTS_MANIFEST_20261214.json':'d7d7ad1dda86c6899ce66ab9bcc34a4b2a527a236af2a08b981e0b45133623e0',S/'CHUNK_EMISSION_MANIFEST.json':'784ce4c1bbc59792e43d827402cd63aa7ea8a1e96cc64dad902a15231ae39b0f',
S/'BATCH_PLAN.json':'c64ff5913a0a8d77ad8081df108d966e82c1c1db4715c2a36f38e4af60da5693',
S/'ADAPTER_EMISSION_MANIFEST.json':'707c54185b1b1feb1d774aaa7f64b861a89acc2c8e16b37c1cb26070b4ab8ac3',
A/'F031_V31_FULL_QUEUE_INVENTORY_V3_20261212.json':'f5f76486d372b0f4b3723e2c5b9317fb3ad7d23add67f0ddd5488694bcd44959',
A/'GROUP_PRODUCTION_IMPORT_LOCK.json':'e21457d2da132c3e0ab2dd1ea6e7d9f9f94228d653817fdc92bc4692b3fdb880',
A/'CANONICAL_INPUTS_PARENT_OBJECT_LOCK.json':'749f95b99c2a7af149183e9fe5adc8ec48b99c43b166e6c1e42bb94579ff58ce',
R/'V31CanonicalInputs.json':'1c062b3fafc298f30965b0cc80f7ae33dd0b7ac0a904efa23f253d8500c97ff8'}
ALLOW={'propext','Classical.choice','Quot.sound'}
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(2**20),b''): h.update(b)
    return h.hexdigest()
def read(p): return json.loads(p.read_text())
def checkhash(p,h): req(sha(p)==h,'identity '+str(p))
def audit_axiom(log,n):
    a=re.findall(r"^'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*$",log.read_text(),re.M)
    req(len(a)==1,'missing or duplicate axiom audit '+n)
    v={x.strip() for x in a[0].split(',') if x.strip()}
    req(v<=ALLOW,'forbidden axioms '+n+str(v))
    return sorted(v)
def main():
    req(not sys.flags.optimize,'no optimized python')
    for p,h in PIN.items(): checkhash(p,h)
    chunks=read(S/'CHUNK_EMISSION_MANIFEST.json')
    req(len(chunks)==61 and sum(x['joins'] for x in chunks)==1365,'chunk manifest census')
    c,=[x for x in chunks if x['module']==NAME]
    deps=['V31Batch11304_'+str(i).zfill(3)+'Accepted' for i in range(1)]
    req(c['deps']==deps and c['batches']==1 and c['joins']==0,'chunk 11304 frozen inventory')
    checkhash(S/(NAME+'.lean'),c['sha256'])
    plan={x['module']:x for x in read(S/'BATCH_PLAN.json')}
    inv={x['module']:x for x in read(A/'F031_V31_FULL_QUEUE_INVENTORY_V3_20261212.json')['rows']}
    ad={x['module']:x for x in read(S/'ADAPTER_EMISSION_MANIFEST.json')}
    root=read(R/'V31CanonicalInputs.json'); tools={k:sha(pathlib.Path('/opt/lean/bin')/k) for k in ['lean','leanchecker']}
    req(root['status']=='PRODUCTION_CANONICAL_INPUTS_PASS' and root['strict_exit']==root['kernel_exit']==0 and root['compiler_sha256']==tools,'root receipt')
    locks=read(A/'GROUP_PRODUCTION_IMPORT_LOCK.json'); roots=read(A/'CANONICAL_INPUTS_PARENT_OBJECT_LOCK.json')
    expected={k[:-6].replace('/','.'):(C/k).resolve() for k in locks if k.endswith('.olean')}
    relocation=read(A/'F031_RELOCATED_IMPORTS_MANIFEST_20261214.json')
    req(relocation['status']=='RELOCATED_EXACT_OBJECTS_NOT_KERNEL_ACCEPTANCE' and relocation['root']==str(C) and relocation['lock_sha256']==PIN[A/'GROUP_PRODUCTION_IMPORT_LOCK.json'] and set(relocation['entries'])==set(locks),'relocation provenance')
    legacy=A/'F031_LEGACY_RELOCATED_RECEIPT_COMPATIBILITY_20261214.json'
    old=A/'ROW_LOCAL_IMPORT_LOCK.json'
    old_hash='a110d59cbad2bcd6b04e8fac0b43b5bf3d1dd47a07c0a72dc76afa109ba49fee'
    checkhash(old,old_hash)
    compat=read(legacy); compat_hash=sha(legacy)
    req(compat['status']=='RELOCATED_HISTORICAL_RECEIPT_COMPATIBILITY_PASS_NOT_NEW_KERNEL_REPLAY' and compat['old_lock_sha256']==old_hash and compat['group_lock_sha256']==PIN[A/'GROUP_PRODUCTION_IMPORT_LOCK.json'] and compat['relocation_manifest_sha256']==PIN[A/'F031_RELOCATED_IMPORTS_MANIFEST_20261214.json'] and compat['formula_accepted'] is False,'legacy compatibility gate')
    old_locks=read(old)
    req(len(old_locks)==compat['old_lock_entries'] and all(k in locks and v['sha256']==locks[k]['sha256'] for k,v in old_locks.items()),'legacy lock byte subset')
    def verify_base():
        checkhash(old,old_hash); checkhash(legacy,compat_hash)
        for p,h in PIN.items(): checkhash(p,h)
        checkhash(S/(NAME+'.lean'),c['sha256'])
        for k,v in locks.items():
            e=relocation['entries'][k]
            req(e['original_target']==v['target'] and e['sha256']==v['sha256'] and (C/k).is_file() and not (C/k).is_symlink() and (C/k).stat().st_size==e['size'],'relocated binding '+k)
            checkhash(C/k,v['sha256'])
        for k,h in roots.items(): checkhash(L/k,h)
        for n,v in root['stages'].items():
            for k,f in [('source_sha256',(S if n=='V31CanonicalInputs' else A)/(n+'.lean')),('object_sha256',L/(n+'.olean')),('strict_log_sha256',R/(n+'.strict.log')),('kernel_log_sha256',R/(n+'.kernel.log'))]: checkhash(f,v[k])
        req(tools=={k:sha(pathlib.Path('/opt/lean/bin')/k) for k in tools},'changed compiler')
    expected.update({k[:-6]:(L/k).resolve() for k in roots if k.endswith('.olean')})
    expected['V31CanonicalInputs']=(L/'V31CanonicalInputs.olean').resolve()
    def verify_groups():
        receipts={}
        for n in deps:
            m=n.removesuffix('Accepted'); lp=R/(m+'.local.json'); gp=R/(n+'.json'); a=read(lp); b=read(gp)
            req(a['status']=='PRODUCTION_ROW_LOCAL_PASS' and b['status']=='PRODUCTION_GROUP_FACTS_PASS' and a['module']==b['local_module']==m and b['module']==n and b['formula_accepted'] is False,'group scope '+m)
            req(a['import_lock_sha256']==old_hash and b['import_lock_sha256']==PIN[A/'GROUP_PRODUCTION_IMPORT_LOCK.json'] and b['canonical_inputs_receipt_sha256']==PIN[R/'V31CanonicalInputs.json'] and b['local_receipt_sha256']==sha(lp),'group provenance '+m)
            req(a['compiler_sha256']==b['compiler_sha256']==tools,'group compiler '+m)
            req(compat['records'][m]==dict(local_receipt_sha256=sha(lp),group_receipt_sha256=sha(gp),source_sha256=a['source_sha256'],group_source_sha256=b['source_sha256']),'historical receipt binding '+m)
            req(a['source_sha256']==inv[m]['original_local_source_sha256'],'legacy local original source '+m)
            req(str(b['charge'])==str(plan[m]['charge'])==str(inv[m]['charge']) and ad[n]['deps']==[m,'V31CanonicalInputs','CompactGuardedCatalog'],'group charge/dependencies '+m)
            checkhash(S/(m+'.lean'),a['source_sha256']); checkhash(S/(n+'.lean'),ad[n]['sha256']); req(b['source_sha256']==ad[n]['sha256'],'group source '+n)
            if a['source_sha256']!=inv[m]['original_local_source_sha256']:
                fp=A/('ROW_LOCAL_FALLBACK_'+m.removeprefix('V31Batch')+'.json'); fb=read(fp)
                req(sha(fp)==a['fallback_record_sha256'] and a['fallback']==fb and fb['source_sha256']==a['source_sha256'] and fb['original_source_sha256']==inv[m]['original_local_source_sha256'] and fb['module']==m and fb['source_slice']==plan[m]['source_slice'] and str(fb['charge'])==str(plan[m]['charge']) and fb['subdivision']==[4,4],'fallback identity '+m)
                orig=[f for f in A.glob('RowLocalFailedAttempt_*/*') if f.name==m+'.lean' and sha(f)==fb['original_source_sha256']]
                req(len(orig)==1,'fallback original '+m)
                checkhash(orig[0].parent/(m+'.local.strict.log'),fb['original_failed_log_sha256'])
                target='theorem numeric_checked : rows.all (numericCheck (directIntegral t a) l)=true := by decide +kernel'
                replacement='\n'.join(['def rowPart0 : List Row := (rows.drop 0).take 4','theorem numeric_part0 : rowPart0.all (numericCheck (directIntegral t a) l)=true := by decide +kernel','def rowPart1 : List Row := (rows.drop 4).take 4','theorem numeric_part1 : rowPart1.all (numericCheck (directIntegral t a) l)=true := by decide +kernel','theorem numeric_parts_identity : rowPart0 ++ rowPart1 = rows := by rfl','theorem numeric_checked : rows.all (numericCheck (directIntegral t a) l)=true := by','  rw [← numeric_parts_identity]','  simp only [List.all_append, numeric_part0, numeric_part1, Bool.and_self]'])
                req(fb['changed_proof']==target and fb['exact_replacement']==replacement and orig[0].read_text().count(target)==1 and orig[0].read_text().replace(target,replacement)==(S/(m+'.lean')).read_text(),'fallback proof-only difference '+m)
            for x in [a,b,*b['stages'].values(),b['catalog_stage']]: req(x['strict_exit']==x['kernel_exit']==0,'failed stage '+m)
            for x in [a,b]:
                req(all(set(v)<=ALLOW for v in x['axioms'].values()),'axioms '+m)
                checkhash(L/(x['module']+'.olean'),x['object_sha256'])
            for k,f in [('strict_log_sha256',R/(m+'.local.strict.log')),('kernel_log_sha256',R/(m+'.local.kernel.log')),('audit_source_sha256',A/(m+'LocalAudit.lean')),('audit_object_sha256',L/(m+'LocalAudit.olean')),('audit_strict_log_sha256',R/(m+'LocalAudit.strict.log')),('audit_kernel_log_sha256',R/(m+'LocalAudit.kernel.log'))]: checkhash(f,a[k])
            for suffix,h in a.get('reused_object_family',{}).items():
                req(suffix in {'.olean','.olean.private','.olean.server','.ir','.ir.sig'},'sidecar name')
                checkhash(L/(m+suffix),h)
            req(set(b['stages'])=={n,n+'ProductionAudit'},'group stage inventory')
            for mod,v in b['stages'].items():
                for k,f in [('source_sha256',(S if mod==n else A)/(mod+'.lean')),('object_sha256',L/(mod+'.olean')),('strict_log_sha256',R/(mod+'.strict.log')),('kernel_log_sha256',R/(mod+'.kernel.log'))]: checkhash(f,v[k])
            cat=b['catalog_stage']; cat_src=pathlib.Path('/workspace/f031-v31-allchunk-emitter.BZAVmK/src/CompactGuardedCatalog.lean')
            for k,f in [('source_sha256',cat_src),('object_sha256',L/'CompactGuardedCatalog.olean'),('strict_log_sha256',R/'CompactGuardedCatalog.strict.log'),('kernel_log_sha256',R/'CompactGuardedCatalog.kernel.log')]: checkhash(f,cat[k])
            req(all(set(v)<=ALLOW for v in b['catalog_axioms'].values()),'catalog axioms')
            expected[m]=(L/(m+'.olean')).resolve(); expected[n]=(L/(n+'.olean')).resolve()
            expected['CompactGuardedCatalog']=(L/'CompactGuardedCatalog.olean').resolve()
            receipts[n]={'local_receipt_sha256':sha(lp),'group_receipt_sha256':sha(gp)}
        req(sum(int(plan[n.removesuffix('Accepted')]['charge']) for n in deps)==int(c['charge']),'chunk charge sum')
        return receipts
    verify_base(); receipts=verify_groups()
    print('CHUNK_11304_PARENT_RECEIPTS_PASS',len(receipts),c['charge'],flush=True)
    # Use the same live dependency resolver as the existing group production.
    sys.path.insert(0,str(P))
    from audit.extend_historical_imports_v2 import closure
    W=P/'audit'/'Chunk11304Production20261214'
    req(not W.exists(),'existing chunk attempt: inspect, do not overwrite')
    W.mkdir()
    env=dict(os.environ,LEAN_PATH=f'{W}:{L}:{C}')
    def live_check(imports,label):
        live=closure(env['LEAN_PATH'],imports,label)
        req(all(n in expected and expected[n]==f for n,f in live.items()),'unlocked/shadowed imports '+str([n for n,f in live.items() if expected.get(n)!=f][:20]))
        return {n:sha(f) for n,f in sorted(live.items())}
    before=live_check(['SourceBinding','ImbalancedChen.P4AOriginalCompactConcretePartition',*deps],'Chunk11304Production20261214ParentClosure')
    (W/'parent-closure.json').write_text(json.dumps(before,sort_keys=True)+'\n')
    chunk=W/(NAME+'.lean'); chunk.write_bytes((S/chunk.name).read_bytes())
    audit=W/(NAME+'TypeAudit.lean')
    audit.write_text('\n'.join(['import '+NAME,'open ImbalancedChen','open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf','open P2OriginalCompactOriginalCertificateAcceptance','open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition','open F031V31','theorem exactChunk11304 : GroupFacts F031V31Rows.xs11304 (rows_11304.map toRect) ('+str(c['charge'])+' : ℤ) := F031V31Rows.facts11304','#print axioms F031V31Rows.facts11304','#print axioms exactChunk11304','']))
    def run(args,log):
        with log.open('wb') as f: r=subprocess.run(args,cwd=W,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=900)
        req(r.returncode==0,'failed '+str(log)+'\n'+log.read_text(errors='replace')[-2000:])
    stages={}
    for n,src in [(NAME,chunk),(NAME+'TypeAudit',audit)]:
        obj=W/(n+'.olean'); strict=W/(n+'.strict.log'); kernel=W/(n+'.kernel.log')
        run(['/opt/lean/bin/lean','-j1','-M8500','-DwarningAsError=true','-DmaxRecDepth=20000','-DmaxHeartbeats=4000000','--root='+str(W),'-o',str(obj),str(src)],strict)
        run(['/opt/lean/bin/leanchecker','-v',n],kernel)
        expected[n]=obj.resolve()
        stages[n]=dict(strict_exit=0,kernel_exit=0,source_sha256=sha(src),object_sha256=sha(obj),strict_log_sha256=sha(strict),kernel_log_sha256=sha(kernel))
        print('CHUNK_STAGE_STRICT_KERNEL_PASS',n,flush=True)
    axes={'chunk':audit_axiom(W/(NAME+'.strict.log'),'F031V31Rows.facts11304'),'audit':audit_axiom(W/(NAME+'TypeAudit.strict.log'),'exactChunk11304')}
    after=live_check([NAME,NAME+'TypeAudit'],'Chunk11304Production20261214LiveClosure')
    req(all(after.get(n)==h for n,h in before.items()),'parent closure changed')
    verify_base(); req(verify_groups()==receipts,'parent receipt changed')
    checkhash(chunk,c['sha256'])
    for n,v in stages.items():
        for k,f in [('source_sha256',W/(n+'.lean')),('object_sha256',W/(n+'.olean')),('strict_log_sha256',W/(n+'.strict.log')),('kernel_log_sha256',W/(n+'.kernel.log'))]: checkhash(f,v[k])
    (W/'live-closure.json').write_text(json.dumps(after,sort_keys=True)+'\n')
    rec=dict(status='ISOLATED_CONCRETE_CHUNK_PASS_NOT_FORMULA_ACCEPTANCE',module=NAME,charge=c['charge'],dependencies=receipts,stages=stages,axioms=axes,compiler_sha256=tools,manifest_sha256=PIN[S/'CHUNK_EMISSION_MANIFEST.json'],parent_closure_sha256=sha(W/'parent-closure.json'),live_closure_sha256=sha(W/'live-closure.json'),formula_accepted=False,shared_promotion=False,legacy_compatibility_sha256=compat_hash,legacy_local_lock_sha256=old_hash,physical_import_root=str(C),relocation_manifest_sha256=PIN[A/'F031_RELOCATED_IMPORTS_MANIFEST_20261214.json'])
    out=W/'receipt.json'; out.write_text(json.dumps(rec,indent=2)+'\n')
    print('CHUNK_11304_ISOLATED_PASS',sha(out),json.dumps(rec),flush=True)
if __name__=='__main__': main()
