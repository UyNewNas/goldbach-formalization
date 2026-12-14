"""Execute one exact inventory tranche with the already accepted isolated runner.
No mathematical changes, no shared promotion, stop at the first rejected stage.
"""
import pathlib,json,hashlib,subprocess,sys
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
PLAN=P/'src/BATCH_PLAN.json'
R=P/'receipts'; L=P/'lib'
T=P/'run_group_facts_relocated_template_229_016_20261214.py'
INVENTORY=P/'audit/F031_V31_FULL_QUEUE_INVENTORY_V3_20261212.json'
INVENTORY_SHA='f5f76486d372b0f4b3723e2c5b9317fb3ad7d23add67f0ddd5488694bcd44959'
ALLOW={'propext','Classical.choice','Quot.sound'}
ROOT='1c062b3fafc298f30965b0cc80f7ae33dd0b7ac0a904efa23f253d8500c97ff8'
LOCK='e21457d2da132c3e0ab2dd1ea6e7d9f9f94228d653817fdc92bc4692b3fdb880'
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def check(n):
    lp=R/(n+'.local.json'); gp=R/(n+'Accepted.json')
    l=json.loads(lp.read_text()); g=json.loads(gp.read_text())
    req(l['status']=='PRODUCTION_ROW_LOCAL_PASS' and g['status']=='PRODUCTION_GROUP_FACTS_PASS' and g['module']==n+'Accepted' and l['module']==g['local_module']==n,'receipt status')
    req(g['canonical_inputs_receipt_sha256']==ROOT and l['import_lock_sha256']==g['import_lock_sha256']==LOCK and sha(lp)==g['local_receipt_sha256'],'receipt identity')
    req(l['compiler_sha256']==g['compiler_sha256'] and g['formula_accepted'] is False,'receipt scope')
    for x in [l,g,*g['stages'].values(),g['catalog_stage']]:
        req(x['strict_exit']==x['kernel_exit']==0,'failed stage')
    for x in [l,g]:
        req(all(set(v)<=ALLOW for v in x['axioms'].values()),'axiom audit')
        req(sha(L/(x['module']+'.olean'))==x['object_sha256'],'object changed')
    print('TRANCHE_RECEIPT_VERIFIED',n,sha(lp),sha(gp),flush=True)
def main():
    req(sha(PLAN)=='c64ff5913a0a8d77ad8081df108d966e82c1c1db4715c2a36f38e4af60da5693','frozen plan')
    req(sha(T)=='d7d9a401b79d385864a4bce140598dc3a1874e747ecb8ac9f98e535047d40ee6','template changed')
    text=T.read_text()
    names=[x['module'] for x in json.loads(PLAN.read_text())]
    req(sha(INVENTORY)==INVENTORY_SHA,'inventory changed')
    inv=json.loads(INVENTORY.read_text())
    req([r['module'] for r in inv['rows']]==names,'inventory plan identity')
    ready=[r['module'] for r in inv['rows'] if r['status']=='READY_FOR_STRICT_RUNNER']
    req(len(ready)==1393 and inv['proposed_six_group_tranches']==[ready[i:i+6] for i in range(0,len(ready),6)],'inventory queue identity')
    req(sys.argv[1:]==['10'],'only frozen tranche 10 authorized')
    k=int(sys.argv[1]); req(1<=k<=len(inv['proposed_six_group_tranches']),'tranche index')
    targets=inv['proposed_six_group_tranches'][k-1]
    previous=inv['proposed_six_group_tranches'][k-2] if k>1 else ['V31Batch257_'+str(j).zfill(3) for j in range(4)]
    req(previous==['V31Batch698_'+str(i).zfill(3) for i in range(11,17)],'tranche 9 predecessor inventory')
    req(targets==['V31Batch698_017','V31Batch698_018','V31Batch698_019','V31Batch942_000','V31Batch942_001','V31Batch942_002'],'tranche 10 target inventory')
    relocation=P/'audit/F031_RELOCATED_IMPORTS_MANIFEST_20261214.json'
    relocation_hash='d7d7ad1dda86c6899ce66ab9bcc34a4b2a527a236af2a08b981e0b45133623e0'
    req(sha(relocation)==relocation_hash,'relocation manifest identity')
    for predecessor in previous:
        check(predecessor)
        a=json.loads((R/(predecessor+'.local.json')).read_text())
        g=json.loads((R/(predecessor+'Accepted.json')).read_text())
        req(a.get('relocation_manifest_sha256')==g.get('relocation_manifest_sha256')==relocation_hash,'predecessor relocation provenance '+predecessor)
    print('TRANCHE_INDEX',k,targets,flush=True)
    fallback_template=P/'run_group_facts_relocated_contiguous443_007_20261214.py'
    req(sha(fallback_template)=='9cd813213086a7b746fee45e24a07900ab4bd614fd1355734c82f5b60e876fc8','fallback template identity')
    frozen_plan={r['module']:r for r in json.loads(PLAN.read_text())}
    frozen_rows={r['module']:r for r in inv['rows']}
    for n in targets:
        if k==2 and n=='V31Batch443_007':
            check(n)
            a=json.loads((R/(n+'.local.json')).read_text())
            g=json.loads((R/(n+'Accepted.json')).read_text())
            fp=P/'audit/ROW_LOCAL_FALLBACK_443_007.json'
            fb=json.loads(fp.read_text())
            req(sha(fp)==a['fallback_record_sha256'] and a['fallback']==fb and fb['module']==n and fb['subdivision']==[4,4],'accepted fallback record')
            req(fb['original_source_sha256']==frozen_rows[n]['original_local_source_sha256'] and fb['charge']==g['charge']==str(frozen_plan[n]['charge']) and fb['source_slice']==frozen_plan[n]['source_slice'],'fallback frozen demand')
            req(sha(P/'src'/(n+'.lean'))==a['source_sha256']==fb['source_sha256'] and sha(P/'src'/(n+'Accepted.lean'))==g['source_sha256']==frozen_rows[n]['group_source_sha256'],'accepted fallback sources')
            print('TRANCHE_REUSE_ACCEPTED_FALLBACK',n,flush=True)
            continue
        if k==2 and n=='V31Batch443_006':
            check(n)
            lp=R/(n+'.local.json'); gp=R/(n+'Accepted.json')
            a=json.loads(lp.read_text()); c=json.loads(gp.read_text())
            req(sha(lp)=='ebf029018ab85d6080c1b321609773e5eb63fa3581280eb9deb9482225ba4b44' and a['object_sha256']=='4a88033a4c5e2c8896d3e4a2e32a7f42ae39a1dacde47ce3448e4159380b1752' and c['object_sha256']=='8fc9cc8ff971aca16582b4bddc6b847d0749f6aad7a15f0e7199dfa2fc89e821','accepted fallback identity')
            req(sha(P/'src'/(n+'.lean'))=='fda8022f563ff3aceb68652eb639c62ed8fd94d234da67fef25c6f04943eafc8' and sha(P/'src'/(n+'Accepted.lean'))=='1e6fb15c6ef2aab0346c3c384de43827c73a74757b0d4d87ac0c8239b2ed900f','accepted fallback source identity')
            req(a['fallback_record_sha256']=='973db5b717f04feacf61e0c29a2b08fd4cedc264a59bf465c3e3b2979e779472' and sha(P/'audit/ROW_LOCAL_FALLBACK_443_006.json')==a['fallback_record_sha256'],'fallback record identity')
            print('TRANCHE_REUSE_ACCEPTED_FALLBACK',n,flush=True)
            continue
        b=n.removeprefix('V31Batch')
        req(sha(PLAN)=='c64ff5913a0a8d77ad8081df108d966e82c1c1db4715c2a36f38e4af60da5693','plan changed')
        req(sha(T)=='d7d9a401b79d385864a4bce140598dc3a1874e747ecb8ac9f98e535047d40ee6','template changed')
        f=P/('run_group_facts_tranche03_'+b+'_20261212.py')
        req(not f.exists(),'duplicate runner '+n)
        for p in [L/(n+'.olean'),L/(n+'Accepted.olean'),R/(n+'.local.json'),R/(n+'Accepted.json'),R/(n+'.local.pending.json')]:
            req(not p.exists(),'existing stage '+str(p))
        f.write_text(text.replace('229_016',b))
        print('TRANCHE_START',n,sha(f),flush=True)
        ret=subprocess.run(['python3','-u',str(f)],cwd=P)
        if ret.returncode!=0:
            fail=R/(n+'.local.strict.log')
            req(fail.is_file(),'isolated runner failed outside numeric reduction: '+n)
            err=fail.read_text()
            req(err.count('error:')==1 and 'Tactic `decide` failed for proposition' in err and 'did not reduce to `isTrue` or `isFalse`' in err and 'rows.all (numericCheck (directIntegral t a) l)' in err,'not a single recognized numeric reduction failure: '+n)
            req(frozen_plan[n]['rows']==8 and sha(P/'src'/(n+'.lean'))==frozen_rows[n]['original_local_source_sha256'],'fallback exact 8-row input')
            for p in [L/(n+'.olean'),L/(n+'Accepted.olean'),L/(n+'LocalAudit.olean'),L/(n+'AcceptedProductionAudit.olean'),P/'audit'/(n+'LocalAudit.lean'),P/'audit'/(n+'AcceptedProductionAudit.lean'),R/(n+'.local.json'),R/(n+'Accepted.json'),R/(n+'.local.pending.json')]:
                req(not p.exists(),'partial state; stop for review '+str(p))
            req(sha(fallback_template)=='9cd813213086a7b746fee45e24a07900ab4bd614fd1355734c82f5b60e876fc8','fallback template changed')
            recovery=P/('run_group_facts_auto_contiguous_'+b+'_20261212.py')
            req(not recovery.exists(),'duplicate recovery '+n)
            origin='inventory_tranche_'+str(k)+'_'+b
            recovery.write_text(fallback_template.read_text().replace('443_007',b).replace('443007',b.replace('_','')).replace('bd2fdb59545a4335864a90023b45ddbf',origin))
            print('TRANCHE_AUTO_FALLBACK_4_4',n,sha(fail),sha(recovery),flush=True)
            rr=subprocess.run(['python3','-u',str(recovery)],cwd=P)
            req(rr.returncode==0,'4+4 fallback failed; stop for frozen singleton review: '+n)
        check(n)
        a=json.loads((R/(n+'.local.json')).read_text())
        g=json.loads((R/(n+'Accepted.json')).read_text())
        req(a.get('relocation_manifest_sha256')==g.get('relocation_manifest_sha256')==relocation_hash,'target relocation provenance '+n)
    print('TRANCHE_PASS',len(targets),'INDEX',k,flush=True)
if __name__=='__main__': main()
