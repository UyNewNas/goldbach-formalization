"""Execute one exact inventory tranche with the already accepted isolated runner.
No mathematical changes, no shared promotion, stop at the first rejected stage.
"""
import pathlib,json,hashlib,subprocess,sys
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
PLAN=P/'src/BATCH_PLAN.json'
R=P/'receipts'; L=P/'lib'
T=P/'run_group_facts_tranche03_229_016_20261212.py'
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
    req(sha(T)=='dfa6e1c9ac3dd9c86dca5a2045c3e018e6d910bd6edf9aca98e65f8d55e0f4c7','template changed')
    text=T.read_text()
    names=[x['module'] for x in json.loads(PLAN.read_text())]
    req(sha(INVENTORY)==INVENTORY_SHA,'inventory changed')
    inv=json.loads(INVENTORY.read_text())
    req([r['module'] for r in inv['rows']]==names,'inventory plan identity')
    ready=[r['module'] for r in inv['rows'] if r['status']=='READY_FOR_STRICT_RUNNER']
    req(len(ready)==1393 and inv['proposed_six_group_tranches']==[ready[i:i+6] for i in range(0,len(ready),6)],'inventory queue identity')
    k=int(sys.argv[1]); req(1<=k<=len(inv['proposed_six_group_tranches']),'tranche index')
    targets=inv['proposed_six_group_tranches'][k-1]
    previous=inv['proposed_six_group_tranches'][k-2] if k>1 else ['V31Batch257_'+str(j).zfill(3) for j in range(4)]
    for predecessor in previous: check(predecessor)
    print('TRANCHE_INDEX',k,targets,flush=True)
    for n in targets:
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
        req(sha(T)=='dfa6e1c9ac3dd9c86dca5a2045c3e018e6d910bd6edf9aca98e65f8d55e0f4c7','template changed')
        f=P/('run_group_facts_tranche03_'+b+'_20261212.py')
        req(not f.exists(),'duplicate runner '+n)
        for p in [L/(n+'.olean'),L/(n+'Accepted.olean'),R/(n+'.local.json'),R/(n+'Accepted.json'),R/(n+'.local.pending.json')]:
            req(not p.exists(),'existing stage '+str(p))
        f.write_text(text.replace('229_016',b))
        print('TRANCHE_START',n,sha(f),flush=True)
        ret=subprocess.run(['python3','-u',str(f)],cwd=P)
        req(ret.returncode==0,'isolated runner failed: '+n)
        check(n)
    print('TRANCHE_PASS',len(targets),'INDEX',k,flush=True)
if __name__=='__main__': main()
