"""Execute six consecutive frozen groups across the frozen chunk boundary with the already accepted isolated runner.
No mathematical changes, no shared promotion, stop at the first rejected stage.
"""
import pathlib,json,hashlib,subprocess
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
PLAN=P/'src/BATCH_PLAN.json'
R=P/'receipts'; L=P/'lib'
T=P/'run_group_facts_tranche03_229_016_20261212.py'
TARGETS=['229_025','229_026','257_000','257_001','257_002','257_003']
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
    i=names.index('V31Batch229_024')
    targets=['V31Batch'+b for b in TARGETS]
    req(names[i+1:i+1+len(targets)]==targets,'frozen order')
    req(names[i-3:i+1]==['V31Batch229_'+b for b in ['021','022','023','024']],'predecessor order')
    for predecessor in names[i-3:i+1]: check(predecessor)
    for b,n in zip(TARGETS,targets):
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
    print('TRANCHE_PASS',len(targets),flush=True)
if __name__=='__main__': main()
