"""F031: exact original root join 1198 only; no new mathematics or full root acceptance.
The pending 1197 receipt is bound at execution and must subsequently match its archived production evidence.
"""
import pathlib,hashlib,json,os,subprocess,re,sys
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
A=P/'audit';S=P/'src';L=P/'lib';C=P/'group-production-imports-relocated-20261214'
PINS={"942":"92d8efbc253e819cabff42a582d0b9d5f3b7bb75eb48188705c1f22b4f9d9860","1197":None}
ROOT_BLOCK="def xs1198 : List Row := xs942 ++ xs1197\ntheorem sourceJoin1198 : rows_942.map toRect ++ rows_1197.map toRect = rows_1198.map toRect := by\n  rw [← List.map_append]\n  rfl\ntheorem facts1198 : GroupFacts xs1198 (rows_1198.map toRect) (3596937232778546809673 : ℤ) :=\n  groupTransport _ _ _ _ _\n    (groupAppend xs942 xs1197 _ _ (1656426550375494023880 : ℤ) (1940510682403052785793 : ℤ) facts942 facts1197)\n    sourceJoin1198 (by decide)"
MAN='784ce4c1bbc59792e43d827402cd63aa7ea8a1e96cc64dad902a15231ae39b0f'
RELOC='d7d7ad1dda86c6899ce66ab9bcc34a4b2a527a236af2a08b981e0b45133623e0'
ALLOW={'Classical.choice','Quot.sound','propext'}
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(2**20),b''):h.update(b)
    return h.hexdigest()
def read(p):return json.loads(p.read_text())
def main():
    req(not sys.flags.optimize,'optimized Python forbidden')
    req(sha(S/'CHUNK_EMISSION_MANIFEST.json')==MAN,'manifest identity')
    req(sha(A/'F031_RELOCATED_IMPORTS_MANIFEST_20261214.json')==RELOC,'relocation identity')
    manifest={r['module']:r for r in read(S/'CHUNK_EMISSION_MANIFEST.json')}
    tools={k:sha(pathlib.Path('/opt/lean/bin')/k) for k in ['lean','leanchecker']}
    expected={};dirs=[];exports={};paths={}
    r1197=A/'Chunk1197Production20261214'/'receipt.json'
    req(r1197.is_file(),'Chunk1197 is not yet accepted')
    PINS['1197']=sha(r1197)
    print('ROOT1198_BOUND_1197_RECEIPT',PINS['1197'],flush=True)
    for i,pin in PINS.items():
        n='V31RowChunk'+i;d=A/('Chunk'+i+'Production20261214');dirs.append(d)
        rp=d/'receipt.json';req(sha(rp)==pin,'receipt identity '+n);r=read(rp)
        req(r['status']=='ISOLATED_CONCRETE_CHUNK_PASS_NOT_FORMULA_ACCEPTANCE' and r['module']==n and r['formula_accepted'] is False and r['shared_promotion'] is False and r['compiler_sha256']==tools,'receipt scope '+n)
        req(r['manifest_sha256']==MAN and r['relocation_manifest_sha256']==RELOC and r['charge']==manifest[n]['charge'],'frozen charge/import identity '+n)
        req(set(r['dependencies'])==set(manifest[n]['deps']) and set(r['stages'])=={n,n+'TypeAudit'},'dependency or stage inventory '+n)
        req(all(set(v)<=ALLOW for v in r['axioms'].values()),'axiom receipt '+n)
        req(r['charge']=={'942':'1656426550375494023880','1197':'1940510682403052785793'}[i],'exact root child charge')
        for group,rr in r['dependencies'].items():
            m=group.removesuffix('Accepted')
            req(sha(P/'receipts'/(m+'.local.json'))==rr['local_receipt_sha256'] and sha(P/'receipts'/(group+'.json'))==rr['group_receipt_sha256'],'parent group receipt mismatch '+group)
        for mod,v in r['stages'].items():
            req(v['strict_exit']==v['kernel_exit']==0,'failed stage '+mod)
            for k,f in [('source_sha256',d/(mod+'.lean')),('object_sha256',d/(mod+'.olean')),('strict_log_sha256',d/(mod+'.strict.log')),('kernel_log_sha256',d/(mod+'.kernel.log'))]:req(sha(f)==v[k],'stage identity '+str(f))
        req(sha(d/(n+'.lean'))==manifest[n]['sha256']==sha(S/(n+'.lean')),'source identity '+n)
        lc=d/'live-closure.json';req(sha(lc)==r['live_closure_sha256'],'closure receipt '+n)
        for mod,h in read(lc).items():
            if mod==n+'TypeAudit':continue
            req(mod not in expected or expected[mod]==h,'different dependency bytes '+mod)
            expected[mod]=h
        req(expected[n]==r['stages'][n]['object_sha256'],'chunk closure identity '+n)
        exports[n]={'receipt_sha256':pin,'charge':r['charge'],'object_sha256':expected[n]}
        paths[n]=(d/(n+'.olean')).resolve()
    W=A/'F031RootJoin1198Production20261214';req(not W.exists(),'existing integration attempt');W.mkdir()
    env=dict(os.environ,LEAN_PATH=':'.join(map(str,[W,*dirs,L,C])))
    from audit.extend_historical_imports_v2 import closure
    name='V31RootJoin1198'
    def verify_live(names,label,extra=None):
        live=closure(env['LEAN_PATH'],names,label)
        hashes=dict(expected)
        if extra:hashes.update(extra)
        req(set(live)==set(hashes),'closure inventory delta '+str(sorted(set(live)^set(hashes))[:30]))
        for mod,f in live.items():
            req(sha(f)==hashes[mod],'live closure bytes '+mod)
            if mod in paths:req(f==paths[mod],'shadowed chunk '+mod)
        return {k:sha(v) for k,v in sorted(live.items())}
    before=verify_live(list(exports),'F031RootJoin1198ParentClosure')
    (W/'parent-closure.json').write_text(json.dumps(before,sort_keys=True)+'\n')
    lines=['import '+n for n in exports]+['open ImbalancedChen','open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf','open P2OriginalCompactOriginalCertificateAcceptance','open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition','open F031V31']
    req(sum(int(r['charge']) for r in exports.values())==3596937232778546809673,'exact original root charge')
    lines += ['namespace F031V31Rows',ROOT_BLOCK,'end F031V31Rows','#print axioms F031V31Rows.sourceJoin1198','#print axioms F031V31Rows.facts1198']
    lines += ['theorem exactRoot1198 : GroupFacts F031V31Rows.xs1198 (rows_1198.map toRect) (3596937232778546809673 : ℤ) := F031V31Rows.facts1198','#print axioms exactRoot1198']
    src=W/(name+'.lean');src.write_text('\n'.join(lines)+'\n');obj=W/(name+'.olean')
    strict=W/(name+'.strict.log');kernel=W/(name+'.kernel.log')
    for cmd,log in [(['/opt/lean/bin/lean','-j4','-M12000','-DwarningAsError=true','-DmaxRecDepth=20000','-DmaxHeartbeats=4000000','--root='+str(W),'-o',str(obj),str(src)],strict),(['/opt/lean/bin/leanchecker','-v',name],kernel)]:
        with log.open('wb') as f:r=subprocess.run(cmd,cwd=W,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=900)
        req(r.returncode==0,'failed '+str(log)+'\n'+log.read_text(errors='replace')[-4000:])
    axes={}
    for n in ['F031V31Rows.sourceJoin1198','F031V31Rows.facts1198','exactRoot1198']:
        a=re.findall(r"^'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*$",strict.read_text(),re.M)
        req(len(a)==1,'missing audit '+n);v={x.strip() for x in a[0].split(',') if x.strip()};req(v<=ALLOW,'forbidden axioms '+n);axes[n]=sorted(v)
    after=verify_live([name],'F031RootJoin1198LiveClosure',{name:sha(obj)})
    req(all(after.get(k)==v for k,v in before.items()),'changed closure')
    for i,pin in PINS.items():req(sha(A/('Chunk'+i+'Production20261214')/'receipt.json')==pin,'receipt changed')
    req(sha(S/'CHUNK_EMISSION_MANIFEST.json')==MAN and sha(A/'F031_RELOCATED_IMPORTS_MANIFEST_20261214.json')==RELOC,'final pin check')
    (W/'live-closure.json').write_text(json.dumps(after,sort_keys=True)+'\n')
    rec=dict(status='ORIGINAL_ROOT_JOIN_1198_PASS_NOT_FORMULA_ACCEPTANCE',exports=exports,strict_exit=0,kernel_exit=0,axioms=axes,source_sha256=sha(src),object_sha256=sha(obj),strict_log_sha256=sha(strict),kernel_log_sha256=sha(kernel),live_closure_modules=len(after),live_closure_sha256=sha(W/'live-closure.json'),formula_accepted=False,shared_promotion=False,root_joins_accepted=1,root_join=1198,charge='3596937232778546809673',frozen_root_source_blob='6ecb9e824ba94f924f1e045b00cf9b7abf3c4b85')
    out=W/'receipt.json';out.write_text(json.dumps(rec,indent=2)+'\n')
    print('ROOT_JOIN_1198_PASS',sha(out),json.dumps(rec),flush=True)
if __name__=='__main__':main()
