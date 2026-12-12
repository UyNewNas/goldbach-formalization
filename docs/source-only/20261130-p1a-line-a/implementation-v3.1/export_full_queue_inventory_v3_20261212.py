"""Read-only F031 V3.1 inventory; never compile or promote a proof."""
import pathlib,json,hashlib,collections
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
S=P/'src'; A=P/'audit'; R=P/'receipts'; L=P/'lib'
PIN={S/'BATCH_PLAN.json':'c64ff5913a0a8d77ad8081df108d966e82c1c1db4715c2a36f38e4af60da5693',A/'PRODUCTION_ROW_LOCAL_SOURCE_MANIFEST.json':'8a296d992377f0e424c5c628a71b38a39f1f2f9789730043df36b66383a10ff7',S/'ADAPTER_EMISSION_MANIFEST.json':'707c54185b1b1feb1d774aaa7f64b861a89acc2c8e16b37c1cb26070b4ab8ac3',R/'V31CanonicalInputs.json':'1c062b3fafc298f30965b0cc80f7ae33dd0b7ac0a904efa23f253d8500c97ff8'}
ALLOW={'Classical.choice','Quot.sound','propext'}
def req(x,m):
    if not x: raise RuntimeError(m)
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(2**20),b''): h.update(b)
    return h.hexdigest()
for p,h in PIN.items(): req(sha(p)==h,'changed input '+str(p))
plan=json.loads((S/'BATCH_PLAN.json').read_text())
man={x['module']:x for x in json.loads((A/'PRODUCTION_ROW_LOCAL_SOURCE_MANIFEST.json').read_text())}
ad={x['module']:x for x in json.loads((S/'ADAPTER_EMISSION_MANIFEST.json').read_text())}
req(len(plan)==len(man)==len(ad)==1426 and len({x['module'] for x in plan})==1426,'count mismatch')
root=json.loads((R/'V31CanonicalInputs.json').read_text())
req(root['status']=='PRODUCTION_CANONICAL_INPUTS_PASS' and root['strict_exit']==root['kernel_exit']==0,'root receipt')
tools={k:sha(pathlib.Path('/opt/lean/bin')/k) for k in ['lean','leanchecker']}
req(tools==root['compiler_sha256'],'compiler changed')
def receipt_ok(m):
    lp=R/(m+'.local.json');gp=R/(m+'Accepted.json')
    if not lp.exists() or not gp.exists(): return False
    l=json.loads(lp.read_text());g=json.loads(gp.read_text())
    req(l['module']==g['local_module']==m and g['module']==m+'Accepted','receipt module '+m)
    req(l['status']=='PRODUCTION_ROW_LOCAL_PASS' and g['status']=='PRODUCTION_GROUP_FACTS_PASS' and g['formula_accepted'] is False,'receipt status '+m)
    req(g['canonical_inputs_receipt_sha256']==PIN[R/'V31CanonicalInputs.json'] and sha(lp)==g['local_receipt_sha256'],'receipt identity '+m)
    req(l['compiler_sha256']==g['compiler_sha256']==tools,'receipt compiler '+m)
    group_lock='e21457d2da132c3e0ab2dd1ea6e7d9f9f94228d653817fdc92bc4692b3fdb880'
    local_lock=group_lock
    if m in {'V31Batch229_000','V31Batch3511_000','V31Batch11304_000'}:
        local_lock='a110d59cbad2bcd6b04e8fac0b43b5bf3d1dd47a07c0a72dc76afa109ba49fee'
        req(sha(A/'ROW_LOCAL_IMPORT_LOCK.json')==local_lock,'historical local lock changed')
    req(l['import_lock_sha256']==local_lock and g['import_lock_sha256']==group_lock,'receipt lock '+m)
    for x in [l,g,g['catalog_stage'],*g['stages'].values()]: req(x['strict_exit']==x['kernel_exit']==0,'receipt exit '+m)
    for x in [l,g]: 
        req(all(set(v)<=ALLOW for v in x['axioms'].values()),'receipt axioms '+m)
        req(sha(L/(x['module']+'.olean'))==x['object_sha256'],'receipt object '+m)
    return True
FALLBACK={'V31Batch229_002':'475e2ec824cdcf973efeede4441335205f325060759d11f1f73f7d583097c2d9','V31Batch229_004':'1d2a13460febf79fad30941c854bdd8be617d1896b43cf2ea8341138a1b79494','V31Batch229_005':'5ca2a7193fe1c14d2c607baceec29c0a70dfa747c22a96044888be526b1c6ba6','V31Batch229_006':'f332bb526e78be31def73482027b7404ca45f0bd31b457f2b0da337846fd0cfe'}
rows=[]
for i,p in enumerate(plan):
    m=p['module'];q=ad[m+'Accepted']
    req(q['deps']==[m,'V31CanonicalInputs','CompactGuardedCatalog'] and q['charge']==p['charge']==man[m]['charge'],'contract '+m)
    accepted=receipt_ok(m)
    local_sha=sha(S/(m+'.lean')); group_sha=sha(S/(m+'Accepted.lean'))
    if m in FALLBACK:
        req(accepted and local_sha==FALLBACK[m] and json.loads((R/(m+'.local.json')).read_text())['source_sha256']==local_sha,'historical fallback mismatch '+m)
    else: req(local_sha==man[m]['source_sha256'],'local source hash '+m)
    req(group_sha==q['sha256'],'group source hash '+m)
    if accepted:
        req(json.loads((R/(m+'.local.json')).read_text())['source_sha256']==local_sha and json.loads((R/(m+'Accepted.json')).read_text())['source_sha256']==group_sha,'receipt source identity '+m)
    leftovers=[str(f.relative_to(P)) for f in [L/(m+'.olean'),L/(m+'Accepted.olean'),L/(m+'LocalAudit.olean'),L/(m+'AcceptedProductionAudit.olean'),A/(m+'LocalAudit.lean'),A/(m+'AcceptedProductionAudit.lean'),R/(m+'.local.json'),R/(m+'Accepted.json'),R/(m+'.local.pending.json')] if f.exists()]
    status='RECEIPT_VERIFIED' if accepted else 'REVIEW_EXISTING_STAGE' if leftovers else 'READY_FOR_STRICT_RUNNER'
    rows.append(dict(index=i,module=m,group=m+'Accepted',status=status,charge=str(p['charge']),local_source_sha256=local_sha,original_local_source_sha256=man[m]['source_sha256'],group_source_sha256=q['sha256'],dependencies=q['deps'],existing_stages=leftovers if not accepted else []))
groups=collections.Counter(x['status'] for x in rows)
ready=[x['module'] for x in rows if x['status']=='READY_FOR_STRICT_RUNNER']
result=dict(status='INVENTORY_ONLY_NOT_PROOF_ACCEPTANCE',plan_sha256=PIN[S/'BATCH_PLAN.json'],total=len(rows),counts=dict(groups),rows=rows,ready_in_frozen_order=ready,proposed_six_group_tranches=[ready[i:i+6] for i in range(0,len(ready),6)],formula_accepted=False)
cp=S/'CHUNK_EMISSION_MANIFEST.json'
req(sha(cp)=='784ce4c1bbc59792e43d827402cd63aa7ea8a1e96cc64dad902a15231ae39b0f','chunk manifest')
chunks=json.loads(cp.read_text())
req(len(chunks)==61 and sum(x['joins'] for x in chunks)==1365,'chunk count')
accepted_groups={x['group'] for x in rows if x['status']=='RECEIPT_VERIFIED'}
for c in chunks:
    req(sha(S/(c['module']+'.lean'))==c['sha256'],'chunk source '+c['module'])
    c['missing_group_dependencies']=[n for n in c['deps'] if n not in accepted_groups]
    c['status']='GROUP_DEPS_READY_NOT_CHUNK_ACCEPTED' if not c['missing_group_dependencies'] else 'WAIT_GROUPS'
result['chunks']=chunks
print('CHUNK_DEPS_READY',json.dumps([c['module'] for c in chunks if not c['missing_group_dependencies']]),flush=True)
out=P/'audit/F031_V31_FULL_QUEUE_INVENTORY_V3_20261212.json'
req(not out.exists(),'inventory already exists; preserve snapshot')
out.write_text(json.dumps(result,indent=2)+'\n')
print('QUEUE_INVENTORY',str(out),sha(out),json.dumps(dict(groups)),flush=True)
print('ALL_RECEIPT_VERIFIED',json.dumps([x['module'] for x in rows if x['status']=='RECEIPT_VERIFIED']),flush=True)
print('ALL_READY_IN_FROZEN_ORDER',json.dumps(ready),flush=True)
print('REVIEW_EXISTING_STAGE',json.dumps([x for x in rows if x['status']=='REVIEW_EXISTING_STAGE']),flush=True)
print('PROPOSED_SIX_GROUP_TRANCHES',json.dumps(result['proposed_six_group_tranches']),flush=True)
