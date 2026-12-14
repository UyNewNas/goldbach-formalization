"""F031 exact frozen root joins 1199 and 1200. Source candidate until strict/kernel receipts."""
import pathlib,hashlib,json,os,subprocess,re,sys
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
A=P/'audit';S=P/'src';L=P/'lib';C=P/'group-production-imports-relocated-20261214'
BLOCKS={"699":"def xs699 : List Row := xs540 ++ xs698\ntheorem sourceJoin699 : rows_540.map toRect ++ rows_698.map toRect = rows_699.map toRect := by\n  rw [← List.map_append]\n  rfl\ntheorem facts699 : GroupFacts xs699 (rows_699.map toRect) (1323848045816243691681 : ℤ) :=\n  groupTransport _ _ _ _ _\n    (groupAppend xs540 xs698 _ _ (403191973618129673239 : ℤ) (920656072198114018442 : ℤ) facts540 facts698)\n    sourceJoin699 (by decide)","1198":"def xs1198 : List Row := xs942 ++ xs1197\ntheorem sourceJoin1198 : rows_942.map toRect ++ rows_1197.map toRect = rows_1198.map toRect := by\n  rw [← List.map_append]\n  rfl\ntheorem facts1198 : GroupFacts xs1198 (rows_1198.map toRect) (3596937232778546809673 : ℤ) :=\n  groupTransport _ _ _ _ _\n    (groupAppend xs942 xs1197 _ _ (1656426550375494023880 : ℤ) (1940510682403052785793 : ℤ) facts942 facts1197)\n    sourceJoin1198 (by decide)","1199":"def xs1199 : List Row := xs699 ++ xs1198\ntheorem sourceJoin1199 : rows_699.map toRect ++ rows_1198.map toRect = rows_1199.map toRect := by\n  rw [← List.map_append]\n  rfl\ntheorem facts1199 : GroupFacts xs1199 (rows_1199.map toRect) (4920785278594790501354 : ℤ) :=\n  groupTransport _ _ _ _ _\n    (groupAppend xs699 xs1198 _ _ (1323848045816243691681 : ℤ) (3596937232778546809673 : ℤ) facts699 facts1198)\n    sourceJoin1199 (by decide)","1200":"def xs1200 : List Row := xs443 ++ xs1199\ntheorem sourceJoin1200 : rows_443.map toRect ++ rows_1199.map toRect = rows_1200.map toRect := by\n  rw [← List.map_append]\n  rfl\ntheorem facts1200 : GroupFacts xs1200 (rows_1200.map toRect) (5553799285214759764748 : ℤ) :=\n  groupTransport _ _ _ _ _\n    (groupAppend xs443 xs1199 _ _ (633014006619969263394 : ℤ) (4920785278594790501354 : ℤ) facts443 facts1199)\n    sourceJoin1200 (by decide)"}
CHILDREN={'699':['540','698'],'1198':['942','1197'],'1199':['699','1198'],'1200':['443','1199']}
CHARGES={'443':'633014006619969263394','540':'403191973618129673239','698':'920656072198114018442','942':'1656426550375494023880','1197':'1940510682403052785793','699':'1323848045816243691681','1198':'3596937232778546809673','1199':'4920785278594790501354','1200':'5553799285214759764748'}
PINS={'443':'27310e7becd35c94be668d452d7b58ca7664bb4a72a51142a2366b18b0286902','540':'5b0fd8af4e6399576d4c15ec6728f1a43b33c4e87815700f46f98ce31f9d09b4','698':'09265c1c3606729075ddceddbdabe4e4b9d33b3a7ce1b53b54cbda994bb51966','942':'92d8efbc253e819cabff42a582d0b9d5f3b7bb75eb48188705c1f22b4f9d9860','699':'7d0ab5e6b02a75ddf43fbc547f001cf269d1f72dc3766498a14db6481feccccb'}
MAN='784ce4c1bbc59792e43d827402cd63aa7ea8a1e96cc64dad902a15231ae39b0f'
RELOC='d7d7ad1dda86c6899ce66ab9bcc34a4b2a527a236af2a08b981e0b45133623e0'
BLOB='6ecb9e824ba94f924f1e045b00cf9b7abf3c4b85'
ALLOW={'Classical.choice','Quot.sound','propext'}
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda:f.read(2**20),b''):h.update(b)
    return h.hexdigest()
def read(p):return json.loads(p.read_text())
def mod(i):return ('V31RootJoin' if i in CHILDREN else 'V31RowChunk')+i
def directory(i):return A/(('F031RootJoin' if i in CHILDREN else 'Chunk')+i+'Production20261214')
def source(i):
    lines=['import '+mod(j) for j in CHILDREN[i]]+['open ImbalancedChen','open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf','open P2OriginalCompactOriginalCertificateAcceptance','open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition','open F031V31']
    lines += ['namespace F031V31Rows',BLOCKS[i],'end F031V31Rows',f'#print axioms F031V31Rows.sourceJoin{i}',f'#print axioms F031V31Rows.facts{i}']
    lines += [f'theorem exactRoot{i} : GroupFacts F031V31Rows.xs{i} (rows_{i}.map toRect) ({CHARGES[i]} : ℤ) := F031V31Rows.facts{i}',f'#print axioms exactRoot{i}']
    return '\n'.join(lines)+'\n'
def main():
    req(not sys.flags.optimize,'optimized Python forbidden')
    req(len(sys.argv)==2 and sys.argv[1] in ('1199','1200'),'only frozen joins 1199/1200')
    target=sys.argv[1]; name=mod(target)
    req(sha(S/'CHUNK_EMISSION_MANIFEST.json')==MAN and sha(A/'F031_RELOCATED_IMPORTS_MANIFEST_20261214.json')==RELOC,'frozen pins')
    manifest={r['module']:r for r in read(S/'CHUNK_EMISSION_MANIFEST.json')}
    tools={k:sha(pathlib.Path('/opt/lean/bin')/k) for k in ['lean','leanchecker']}
    expected={}; dirs=[]; paths={}; records={}; snapshots={}
    def merge(dst,src):
        for m,h in src.items():
            req(m not in dst or dst[m]==h,'conflicting closure bytes '+m)
            dst[m]=h
    def load(i):
        if i in records:return records[i]
        n=mod(i);d=directory(i);rp=d/'receipt.json';pin=sha(rp);r=read(rp)
        if i in PINS:req(pin==PINS[i],'pinned receipt '+n)
        req(r['formula_accepted'] is False and r['shared_promotion'] is False and r['charge']==CHARGES[i],'receipt scope '+n)
        req(all(set(v)<=ALLOW for v in r['axioms'].values()),'axiom scope '+n)
        lc=d/'live-closure.json';req(sha(lc)==r['live_closure_sha256'],'closure pin '+n)
        live=read(lc); obj=d/(n+'.olean')
        if i in CHILDREN:
            req(r['status']==f'ORIGINAL_ROOT_JOIN_{i}_PASS_NOT_FORMULA_ACCEPTANCE' and r['root_join']==int(i) and r['root_joins_accepted']==1 and r['strict_exit']==r['kernel_exit']==0 and r['frozen_root_source_blob']==BLOB,'root scope '+n)
            req((d/(n+'.lean')).read_text()==source(i),'exact frozen root source '+n)
            for key,suffix in [('source_sha256','.lean'),('object_sha256','.olean'),('strict_log_sha256','.strict.log'),('kernel_log_sha256','.kernel.log')]:
                req(sha(d/(n+suffix))==r[key],'root stage '+n+suffix)
            children={mod(j):load(j) for j in CHILDREN[i]}
            req(r['exports']=={m:rr['export'] for m,rr in children.items()},'root parent receipts '+n)
            exact={}
            for rr in children.values():merge(exact,rr['live'])
            exact[n]=r['object_sha256'];req(live==exact,'root closure exact '+n)
            oh=r['object_sha256']
        else:
            req(r['status']=='ISOLATED_CONCRETE_CHUNK_PASS_NOT_FORMULA_ACCEPTANCE' and r['module']==n and r['compiler_sha256']==tools and r['manifest_sha256']==MAN and r['relocation_manifest_sha256']==RELOC,'chunk scope '+n)
            m=manifest[n];req(r['charge']==m['charge'] and set(r['dependencies'])==set(m['deps']) and set(r['stages'])=={n,n+'TypeAudit'},'chunk inventory '+n)
            for g,rr in r['dependencies'].items():
                req(sha(P/'receipts'/(g.removesuffix('Accepted')+'.local.json'))==rr['local_receipt_sha256'] and sha(P/'receipts'/(g+'.json'))==rr['group_receipt_sha256'],'chunk group receipt '+g)
            for z,v in r['stages'].items():
                req(v['strict_exit']==v['kernel_exit']==0,'chunk stage '+z)
                for key,suffix in [('source_sha256','.lean'),('object_sha256','.olean'),('strict_log_sha256','.strict.log'),('kernel_log_sha256','.kernel.log')]:
                    req(sha(d/(z+suffix))==v[key],'chunk stage bytes '+z+suffix)
            req(sha(d/(n+'.lean'))==m['sha256']==sha(S/(n+'.lean')),'chunk frozen source '+n)
            oh=r['stages'][n]['object_sha256'];live.pop(n+'TypeAudit',None)
        req(live[n]==oh==sha(obj),'object identity '+n)
        paths[n]=obj.resolve();dirs.append(d);snapshots[rp]=pin
        records[i]={'export':{'receipt_sha256':pin,'charge':r['charge'],'object_sha256':oh},'live':live}
        return records[i]
    for i in CHILDREN[target]:
        rr=load(i);merge(expected,rr['live'])
    exports={mod(i):records[i]['export'] for i in CHILDREN[target]}
    req(sum(int(r['charge']) for r in exports.values())==int(CHARGES[target]),'root charge')
    W=directory(target);req(not W.exists(),'existing attempt');W.mkdir()
    env=dict(os.environ,LEAN_PATH=':'.join(map(str,[W,*dirs,L,C])))
    from audit.extend_historical_imports_v2 import closure
    def verify_live(names,label,want):
        live=closure(env['LEAN_PATH'],names,label)
        req(set(live)==set(want),'closure inventory delta '+str(sorted(set(live)^set(want))[:30]))
        for m,p in live.items():
            req(sha(p)==want[m],'live object bytes '+m)
            if m in paths:req(p==paths[m],'shadowed parent '+m)
        return {m:sha(p) for m,p in sorted(live.items())}
    before=verify_live(list(exports),'F031RootJoin'+target+'ParentClosure',expected)
    (W/'parent-closure.json').write_text(json.dumps(before,sort_keys=True)+'\n')
    src=W/(name+'.lean');src.write_text(source(target));obj=W/(name+'.olean')
    strict=W/(name+'.strict.log');kernel=W/(name+'.kernel.log')
    for cmd,log in [(['/opt/lean/bin/lean','-j4','-M12000','-DwarningAsError=true','-DmaxRecDepth=20000','-DmaxHeartbeats=4000000','--root='+str(W),'-o',str(obj),str(src)],strict),(['/opt/lean/bin/leanchecker','-v',name],kernel)]:
        with log.open('wb') as f:r=subprocess.run(cmd,cwd=W,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=900)
        req(r.returncode==0,'failed '+str(log)+'\n'+log.read_text(errors='replace')[-4000:])
    axes={}
    for n in [f'F031V31Rows.sourceJoin{target}',f'F031V31Rows.facts{target}',f'exactRoot{target}']:
        a=re.findall(r"^'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*$",strict.read_text(),re.M)
        req(len(a)==1,'missing audit '+n);v={x.strip() for x in a[0].split(',') if x.strip()};req(v<=ALLOW,'forbidden axioms '+n);axes[n]=sorted(v)
    after=verify_live([name],'F031RootJoin'+target+'LiveClosure',{**expected,name:sha(obj)})
    req(all(sha(p)==h for p,h in snapshots.items()),'parent receipt changed')
    req(sha(S/'CHUNK_EMISSION_MANIFEST.json')==MAN and sha(A/'F031_RELOCATED_IMPORTS_MANIFEST_20261214.json')==RELOC,'final pin check')
    (W/'live-closure.json').write_text(json.dumps(after,sort_keys=True)+'\n')
    rec=dict(status=f'ORIGINAL_ROOT_JOIN_{target}_PASS_NOT_FORMULA_ACCEPTANCE',exports=exports,strict_exit=0,kernel_exit=0,axioms=axes,source_sha256=sha(src),object_sha256=sha(obj),strict_log_sha256=sha(strict),kernel_log_sha256=sha(kernel),live_closure_modules=len(after),live_closure_sha256=sha(W/'live-closure.json'),formula_accepted=False,shared_promotion=False,root_joins_accepted=1,root_join=int(target),charge=CHARGES[target],frozen_root_source_blob=BLOB)
    out=W/'receipt.json';out.write_text(json.dumps(rec,indent=2)+'\n')
    print('ROOT_JOIN_'+target+'_PASS',sha(out),json.dumps(rec),flush=True)
if __name__=='__main__':main()
