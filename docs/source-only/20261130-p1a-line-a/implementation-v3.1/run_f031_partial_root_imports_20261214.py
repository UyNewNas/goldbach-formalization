"""F031 partial root import integration; no new arithmetic or root acceptance.
Jointly replay the exact five existing chunk exports in a single import environment.
"""
import pathlib,hashlib,json,os,subprocess,re,sys
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
A=P/'audit';S=P/'src';L=P/'lib';C=P/'group-production-imports-relocated-20261214'
PINS={"229":"dbdbf0642766f125c765f181f0ba8705596589e25ca866201cb88be6a9ad54ea","257":"47343628387787edb07a234513b6e8885564e999a5e1ecbe46ba93fad193b44e","443":"27310e7becd35c94be668d452d7b58ca7664bb4a72a51142a2366b18b0286902","540":"5b0fd8af4e6399576d4c15ec6728f1a43b33c4e87815700f46f98ce31f9d09b4","11304":"33a5073e53bea665d3b489860d544ae8c8f74e72e59453f40129cf1ce4eefcba"}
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
    for i,pin in PINS.items():
        n='V31RowChunk'+i;d=A/('Chunk'+i+'Production20261214');dirs.append(d)
        rp=d/'receipt.json';req(sha(rp)==pin,'receipt identity '+n);r=read(rp)
        req(r['status']=='ISOLATED_CONCRETE_CHUNK_PASS_NOT_FORMULA_ACCEPTANCE' and r['module']==n and r['formula_accepted'] is False and r['shared_promotion'] is False and r['compiler_sha256']==tools,'receipt scope '+n)
        req(r['manifest_sha256']==MAN and r['relocation_manifest_sha256']==RELOC and r['charge']==manifest[n]['charge'],'frozen charge/import identity '+n)
        req(set(r['dependencies'])==set(manifest[n]['deps']) and set(r['stages'])=={n,n+'TypeAudit'},'dependency or stage inventory '+n)
        req(all(set(v)<=ALLOW for v in r['axioms'].values()),'axiom receipt '+n)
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
    W=A/'F031PartialRootImports20261214';req(not W.exists(),'existing integration attempt');W.mkdir()
    env=dict(os.environ,LEAN_PATH=':'.join(map(str,[W,*dirs,L,C])))
    from audit.extend_historical_imports_v2 import closure
    name='V31PartialRootImportsAudit'
    def verify_live(names,label,extra=None):
        live=closure(env['LEAN_PATH'],names,label)
        hashes=dict(expected)
        if extra:hashes.update(extra)
        req(set(live)==set(hashes),'closure inventory delta '+str(sorted(set(live)^set(hashes))[:30]))
        for mod,f in live.items():
            req(sha(f)==hashes[mod],'live closure bytes '+mod)
            if mod in paths:req(f==paths[mod],'shadowed chunk '+mod)
        return {k:sha(v) for k,v in sorted(live.items())}
    before=verify_live(list(exports),'F031PartialRootImportsParentClosure')
    (W/'parent-closure.json').write_text(json.dumps(before,sort_keys=True)+'\n')
    lines=['import '+n for n in exports]+['open ImbalancedChen','open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf','open P2OriginalCompactOriginalCertificateAcceptance','open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition','open F031V31']
    for i in PINS:
        rows=f'(rows_{i}.drop 18).map toRect' if i=='229' else f'rows_{i}.map toRect'
        n='V31RowChunk'+i
        lines += [f'theorem exactPartialChunk{i} : GroupFacts F031V31Rows.xs{i} ({rows}) ({exports[n]["charge"]} : ℤ) := F031V31Rows.facts{i}',f'#print axioms exactPartialChunk{i}']
    src=W/(name+'.lean');src.write_text('\n'.join(lines)+'\n');obj=W/(name+'.olean')
    strict=W/(name+'.strict.log');kernel=W/(name+'.kernel.log')
    for cmd,log in [(['/opt/lean/bin/lean','-j1','-M12000','-DwarningAsError=true','-DmaxRecDepth=20000','-DmaxHeartbeats=4000000','--root='+str(W),'-o',str(obj),str(src)],strict),(['/opt/lean/bin/leanchecker','-v',name],kernel)]:
        with log.open('wb') as f:r=subprocess.run(cmd,cwd=W,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=900)
        req(r.returncode==0,'failed '+str(log)+'\n'+log.read_text(errors='replace')[-4000:])
    axes={}
    for i in PINS:
        n='exactPartialChunk'+i
        a=re.findall(r"^'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*$",strict.read_text(),re.M)
        req(len(a)==1,'missing audit '+n);v={x.strip() for x in a[0].split(',') if x.strip()};req(v<=ALLOW,'forbidden axioms '+n);axes[n]=sorted(v)
    after=verify_live([name],'F031PartialRootImportsLiveClosure',{name:sha(obj)})
    req(all(after.get(k)==v for k,v in before.items()),'changed closure')
    for i,pin in PINS.items():req(sha(A/('Chunk'+i+'Production20261214')/'receipt.json')==pin,'receipt changed')
    req(sha(S/'CHUNK_EMISSION_MANIFEST.json')==MAN and sha(A/'F031_RELOCATED_IMPORTS_MANIFEST_20261214.json')==RELOC,'final pin check')
    (W/'live-closure.json').write_text(json.dumps(after,sort_keys=True)+'\n')
    rec=dict(status='PARTIAL_ROOT_IMPORTS_PASS_NOT_ROOT_THEOREM',exports=exports,strict_exit=0,kernel_exit=0,axioms=axes,source_sha256=sha(src),object_sha256=sha(obj),strict_log_sha256=sha(strict),kernel_log_sha256=sha(kernel),live_closure_modules=len(after),live_closure_sha256=sha(W/'live-closure.json'),formula_accepted=False,shared_promotion=False,root_joins_accepted=0)
    out=W/'receipt.json';out.write_text(json.dumps(rec,indent=2)+'\n')
    print('PARTIAL_ROOT_IMPORTS_PASS',sha(out),json.dumps(rec),flush=True)
if __name__=='__main__':main()
