"""Resume one exact inventory tranche with the existing isolated runner.
Source-only candidate; do not deploy until host self-test and real receipt audit pass.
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
TARGET = 'theorem numeric_checked : rows.all (numericCheck (directIntegral t a) l)=true := by decide +kernel'

def expected_split(parts, rows):
    if type(rows) is not int or rows != 8 or not isinstance(parts, list):
        raise ValueError('expected frozen eight-row batch')
    if not all(type(i) is int and i > 0 for i in parts) or sum(parts) != rows:
        raise ValueError('invalid subdivision')
    allowed = ([4, 4], [4, 1, 1, 1, 1], [1, 1, 1, 1, 4], [1]*8)
    if parts not in allowed:
        raise ValueError('not a permitted frozen split')
    lines = []
    offset = 0
    for k, size in enumerate(parts):
        lines += [f'def rowPart{k} : List Row := (rows.drop {offset}).take {size}',
                  f'theorem numeric_part{k} : rowPart{k}.all (numericCheck (directIntegral t a) l)=true := by decide +kernel']
        offset += size
    lines += ['theorem numeric_parts_identity : '+' ++ '.join(f'rowPart{k}' for k in range(len(parts)))+' = rows := by rfl',
              'theorem numeric_checked : rows.all (numericCheck (directIntegral t a) l)=true := by',
              '  rw [← numeric_parts_identity]',
              '  simp only [List.all_append, '+', '.join(f'numeric_part{k}' for k in range(len(parts)))+', Bool.and_self]']
    return '\n'.join(lines)

def verify_split(original, current, record, rows):
    replacement = expected_split(record['subdivision'], rows)
    if record['changed_proof'] != TARGET or record['exact_replacement'] != replacement:
        raise ValueError('proof replacement is not the frozen recipe')
    if original.count(TARGET) != 1 or original.replace(TARGET, replacement) != current:
        raise ValueError('source differs outside exact numeric proof replacement')

def verify_reusable(n, frozen_plan, frozen_rows):
    """Read-only gate: no regeneration or receipt rewriting."""
    check(n)
    a=json.loads((R/(n+'.local.json')).read_text())
    g=json.loads((R/(n+'Accepted.json')).read_text())
    p=frozen_plan[n]; f=frozen_rows[n]
    S=P/'src'; A=P/'audit'
    req(sha(R/'V31CanonicalInputs.json')==ROOT and sha(A/'GROUP_PRODUCTION_IMPORT_LOCK.json')==LOCK,'root/lock identity')
    root=json.loads((R/'V31CanonicalInputs.json').read_text())
    tools={k:sha(pathlib.Path('/opt/lean/bin')/k) for k in ['lean','leanchecker']}
    req(tools==a['compiler_sha256']==g['compiler_sha256']==root['compiler_sha256'],'actual compiler identity')
    req(str(g['charge'])==str(p['charge']),'group charge changed '+n)
    if n in ['V31Batch698_'+str(i).zfill(3) for i in range(4,20)]+['V31Batch942_'+str(i).zfill(3) for i in range(31)]+['V31Batch1197_'+str(i).zfill(3) for i in range(32)]:
        req(a.get('relocation_manifest_sha256')==g.get('relocation_manifest_sha256')=='d7d7ad1dda86c6899ce66ab9bcc34a4b2a527a236af2a08b981e0b45133623e0','relocated receipt identity '+n)
    req(sha(S/(n+'.lean'))==a['source_sha256'],'local source changed '+n)
    req(sha(S/(n+'Accepted.lean'))==g['source_sha256']==f['group_source_sha256'],'adapter changed '+n)
    for key, path in [
        ('strict_log_sha256',R/(n+'.local.strict.log')),
        ('kernel_log_sha256',R/(n+'.local.kernel.log')),
        ('audit_source_sha256',A/(n+'LocalAudit.lean')),
        ('audit_object_sha256',L/(n+'LocalAudit.olean')),
        ('audit_strict_log_sha256',R/(n+'LocalAudit.strict.log')),
        ('audit_kernel_log_sha256',R/(n+'LocalAudit.kernel.log'))]:
        req(sha(path)==a[key],'local evidence changed '+str(path))
    for suffix,h in a.get('reused_object_family',{}).items():
        req(suffix in {'.olean','.olean.private','.olean.server','.ir','.ir.sig'},'unexpected sidecar')
        req(sha(L/(n+suffix))==h,'local sidecar changed '+n+suffix)
    req(set(g['stages'])=={n+'Accepted',n+'AcceptedProductionAudit'},'group stage inventory')
    for m,s in g['stages'].items():
        for key,path in [
            ('source_sha256',(S if m==n+'Accepted' else A)/(m+'.lean')),
            ('object_sha256',L/(m+'.olean')),
            ('strict_log_sha256',R/(m+'.strict.log')),
            ('kernel_log_sha256',R/(m+'.kernel.log'))]:
            req(sha(path)==s[key],'group evidence changed '+str(path))
    if a['source_sha256']!=f['original_local_source_sha256']:
        b=n.removeprefix('V31Batch')
        fp=A/('ROW_LOCAL_FALLBACK_'+b+'.json')
        fb=json.loads(fp.read_text())
        req(sha(fp)==a['fallback_record_sha256'] and a['fallback']==fb,'fallback receipt identity '+n)
        req(fb['module']==n and fb['status']=='FROZEN_CONTIGUOUS_SPLIT_NOT_PROOF','fallback scope '+n)
        req(fb['original_source_sha256']==f['original_local_source_sha256'] and fb['source_sha256']==a['source_sha256'],'fallback source identity '+n)
        req(str(fb['charge'])==str(p['charge']) and fb['source_slice']==p['source_slice'] and fb['row_count']==p['rows'],'fallback frozen demand '+n)
        parts=fb['subdivision']
        req(all(type(i) is int and i>0 for i in parts) and sum(parts)==p['rows'],'fallback subdivision '+n)
        matches=[z for z in A.glob('RowLocalFailedAttempt_*/*') if z.name==n+'.lean' and sha(z)==fb['original_source_sha256']]
        req(len(matches)==1,'missing/ambiguous archived original '+n)
        original=matches[0].read_text()
        req(sha(matches[0].parent/(n+'.local.strict.log'))==fb['original_failed_log_sha256'],'original failure log identity '+n)
        verify_split(original,(S/(n+'.lean')).read_text(),fb,p['rows'])
    print('TRANCHE_REUSE_FULL_EVIDENCE_PASS',n,flush=True)

def accepted_prefix(targets, has_local, has_group, verify):
    """Return only a continuous fully verified prefix; reject holes and half receipts."""
    prefix=[]
    gap=False
    for n in targets:
        l,g=has_local(n),has_group(n)
        req(l==g,'incomplete receipt pair; stop for review '+n)
        if not l:
            gap=True
        else:
            req(not gap,'noncontiguous accepted group; stop for review '+n)
            verify(n)
            prefix.append(n)
    return set(prefix)

def self_test():
    def gate(local,group):
        return accepted_prefix(['a','b','c'],lambda n:n in local,lambda n:n in group,lambda n:None)
    req(gate(set(),set())==set(),'empty')
    req(gate({'a'},{'a'})=={'a'},'prefix')
    req(gate({'a','b','c'},{'a','b','c'})=={'a','b','c'},'complete')
    for l,g in [({'a'},{'a','b'}),({'b'},{'b'}),({'a','c'},{'a','c'})]:
        try: gate(l,g)
        except RuntimeError: pass
        else: raise RuntimeError('unsafe reuse fixture')
    import itertools
    names=list('abcdef'); accepted=rejected=0
    for state in itertools.product(range(4),repeat=6):
        seen=[]
        valid=any(state==(3,)*i+(0,)*(6-i) for i in range(7))
        try:
            out=accepted_prefix(names,lambda n:bool(state[names.index(n)]&1),lambda n:bool(state[names.index(n)]&2),seen.append)
        except RuntimeError:
            req(not valid,'valid prefix rejected'); rejected+=1
        else:
            req(valid and out==set(seen)==set(names[:state.count(3)]),'invalid prefix accepted'); accepted+=1
    req((accepted,rejected)==(7,4089),'prefix census')
    valid=invalid=tamper=0
    for bits in itertools.product([0,1],repeat=7):
        parts=[]; run=1
        for b in bits:
            if b: parts.append(run); run=1
            else: run+=1
        parts.append(run)
        try: replacement=expected_split(parts,8)
        except ValueError: invalid+=1; continue
        valid+=1
        rec=dict(subdivision=parts,changed_proof=TARGET,exact_replacement=replacement)
        original='prefix\n'+TARGET+'\nsuffix'
        current=original.replace(TARGET,replacement)
        verify_split(original,current,rec,8)
        for x,y,z in [(original,current+'\nextra',rec),(original,current,{**rec,'exact_replacement':replacement+'\n-- extra'}),(original,current,{**rec,'changed_proof':'prefix'}),(original+'\n'+TARGET,current,rec)]:
            try: verify_split(x,y,z,8)
            except ValueError: tamper+=1
            else: raise RuntimeError('tampered fallback accepted')
    req((valid,invalid,tamper)==(4,124,16),'split census')
    print('HOST_SELF_TEST_PASS',accepted,rejected,valid,invalid,tamper,flush=True)

def memory_budget(source):
    old="'-M8500'"
    req(source.count(old)==1,'unexpected original Lean memory option')
    req(source.count("'-j1'")>=1,'unexpected original Lean CPU option')
    return source.replace(old,"'-M12000'").replace("'-j1'","'-j4'")

def main():
    if sys.argv[1:]==['--self-test']:
        self_test(); return
    req(sha(PLAN)=='c64ff5913a0a8d77ad8081df108d966e82c1c1db4715c2a36f38e4af60da5693','frozen plan')
    req(sha(T)=='d7d9a401b79d385864a4bce140598dc3a1874e747ecb8ac9f98e535047d40ee6','template changed')
    text=memory_budget(T.read_text())
    names=[x['module'] for x in json.loads(PLAN.read_text())]
    req(sha(INVENTORY)==INVENTORY_SHA,'inventory changed')
    inv=json.loads(INVENTORY.read_text())
    req([r['module'] for r in inv['rows']]==names,'inventory plan identity')
    ready=[r['module'] for r in inv['rows'] if r['status']=='READY_FOR_STRICT_RUNNER']
    req(len(ready)==1393 and inv['proposed_six_group_tranches']==[ready[i:i+6] for i in range(0,len(ready),6)],'inventory queue identity')
    req(len(sys.argv)==2 and sys.argv[1] in ['17','18','19','20'],'only frozen Chunk1197 remaining tranches authorized')
    k=int(sys.argv[1]); req(1<=k<=len(inv['proposed_six_group_tranches']),'tranche index')
    targets=inv['proposed_six_group_tranches'][k-1]
    previous=inv['proposed_six_group_tranches'][k-2] if k>1 else ['V31Batch257_'+str(j).zfill(3) for j in range(4)]
    start=8+6*(k-17)
    req(targets==['V31Batch1197_'+str(i).zfill(3) for i in range(start,start+6)] and previous==['V31Batch1197_'+str(i).zfill(3) for i in range(start-6,start)],'frozen Chunk1197 tranche and predecessor inventory')
    req(sha(P/'audit/F031_RELOCATED_IMPORTS_MANIFEST_20261214.json')=='d7d7ad1dda86c6899ce66ab9bcc34a4b2a527a236af2a08b981e0b45133623e0','relocation manifest')
    for predecessor in previous: check(predecessor)
    print('TRANCHE_INDEX',k,targets,flush=True)
    fallback_template=P/'run_group_facts_relocated_contiguous443_007_20261214.py'
    req(sha(fallback_template)=='9cd813213086a7b746fee45e24a07900ab4bd614fd1355734c82f5b60e876fc8','fallback template identity')
    frozen_plan={r['module']:r for r in json.loads(PLAN.read_text())}
    frozen_rows={r['module']:r for r in inv['rows']}
    # Resume support for ordinary production tranches 8 onward. Keep historical
    # tranche 2's special pinned cases intact. No partial-stage cleanup.
    reuse=set()
    if k>=8:
        for predecessor in previous:
            verify_reusable(predecessor,frozen_plan,frozen_rows)
        reuse=accepted_prefix(targets,lambda n:(R/(n+'.local.json')).is_file(),
            lambda n:(R/(n+'Accepted.json')).is_file(),
            lambda n:verify_reusable(n,frozen_plan,frozen_rows))
    for n in targets:
        if n in reuse: continue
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
            recovery.write_text(memory_budget(fallback_template.read_text()).replace('443_007',b).replace('443007',b.replace('_','')).replace('bd2fdb59545a4335864a90023b45ddbf',origin))
            print('TRANCHE_AUTO_FALLBACK_4_4',n,sha(fail),sha(recovery),flush=True)
            rr=subprocess.run(['python3','-u',str(recovery)],cwd=P)
            req(rr.returncode==0,'4+4 fallback failed; stop for frozen singleton review: '+n)
        check(n)
    for n in targets:
        if k>=8: verify_reusable(n,frozen_plan,frozen_rows)
        else: check(n)
    print('TRANCHE_PASS',len(targets),'INDEX',k,flush=True)
if __name__=='__main__': main()
