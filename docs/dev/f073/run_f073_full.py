#!/usr/bin/env python3
"""Run generated F073 proof DAG. Receipts are written only after strict
compilation, axiom audit and independent leanchecker succeed.
No receipt is derived from the Python arithmetic generator."""
import argparse, concurrent.futures as cf, csv, hashlib, json, os, re, shutil, subprocess, time, bisect
from pathlib import Path
from f073_preflight import validate_provider_bindings, validate_plan_archive
ap=argparse.ArgumentParser()
ap.add_argument('--out',type=Path,default=Path('f073-auto'))
ap.add_argument('--target',default='bench')
ap.add_argument('--jobs',type=int,default=2)
ap.add_argument('--budget',type=float,default=180)
ap.add_argument('--timeout',type=int,default=240)
ap.add_argument('--lean-memory',type=int,default=10000)
ap.add_argument('--state-only',action='store_true')
args=ap.parse_args()
out=args.out.resolve(); plan=json.loads((out/'plan.json').read_text()); modules=plan['modules']
root=out/'src'; lib=out/'lib'; receipts=out/'receipts'; logs=out/'buildlogs'
for p in (lib,receipts,logs):p.mkdir(parents=True,exist_ok=True)
prefix='ImbalancedChen.F073Auto.'
stem=Path('ImbalancedChen/F073Auto')
lean=shutil.which('lean');checker=shutil.which('leanchecker')
assert lean and checker
basepaths=[Path(p).resolve() for p in os.environ.get('LEAN_PATH','').split(':') if p]
# Lean resolves a top-level namespace in the first matching search path.
# Merge the existing provider namespace by symlinks, not copies; F073Auto
# stays isolated in its own generated subdirectory.
ns=lib/'ImbalancedChen';ns.mkdir(parents=True,exist_ok=True)
for basepath in basepaths:
    original=basepath/'ImbalancedChen'
    if not original.is_dir():continue
    for provider in original.iterdir():
        if provider.name=='F073Auto':continue
        dest=ns/provider.name
        if not dest.exists() and not dest.is_symlink():
            dest.symlink_to(provider.absolute(),target_is_directory=provider.is_dir())
env=dict(os.environ,LEAN_PATH=':'.join([str(lib)]+[str(p) for p in basepaths]),LEAN_NUM_THREADS='1')
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def stable(obj):return hashlib.sha256(json.dumps(obj,sort_keys=True).encode()).hexdigest()
def external_hash(name):
    rel=Path(*name.split('.')).with_suffix('.olean')
    for p in basepaths:
        f=p/rel
        if f.is_file():return digest(f)
    raise FileNotFoundError(name)
validate_provider_bindings(lib,
    sorted({e for m in modules.values() for e in m['externals']}), external_hash)
base=stable(dict(lean=subprocess.check_output([lean,'--version'],text=True).strip(),
    lean_sha=digest(Path(lean).resolve()),checker_sha=digest(Path(checker).resolve()),
    external={n:external_hash(n) for n in sorted({e for m in modules.values() for e in m['externals']})},
    flags=['-j1','-M'+str(args.lean_memory),'-DwarningAsError=true']))
def srcpath(n):return root/stem/(n+'.lean')
def olpath(n):return lib/stem/(n+'.olean')
def rcpath(n):return receipts/(n+'.json')
def read_receipt(n):
    try:return json.loads(rcpath(n).read_text())
    except (FileNotFoundError,json.JSONDecodeError):return None
def closure(names):
    seen=set()
    def visit(n):
        if n in seen:return
        seen.add(n)
        for d in modules[n]['deps']:visit(d)
    for n in names:visit(n)
    return seen
def expected(n,done):
    return dict(source=digest(srcpath(n)),baseline=base,
       deps={d:done[d]['receipt_id'] for d in modules[n]['deps']})
def valid(n,done):
    r=read_receipt(n)
    if not r or r.get('inputs')!=expected(n,done) or not olpath(n).is_file():return None
    if r['inputs']['source']!=modules[n]['sha256']:return None
    if r.get('receipt_id')!=stable({k:v for k,v in r.items() if k!='receipt_id'}):return None
    if r.get('olean')!=digest(olpath(n)) or r.get('status')!='VERIFIED':return None
    if not (r.get('compile_exit')==0 and r.get('replay_exit')==0 and r.get('audit_ok')):return None
    return r
def run(n,inputs):
    m=modules[n];p=srcpath(n);o=olpath(n);o.parent.mkdir(parents=True,exist_ok=True)
    assert inputs['source']==m['sha256'],'generated source changed'
    rcpath(n).unlink(missing_ok=True);o.unlink(missing_ok=True)
    compilecmd=[lean,'-j1','-M'+str(args.lean_memory),'-DwarningAsError=true','-o',str(o),str(p.relative_to(root))]
    ts=time.monotonic()
    try:
        with (logs/(n+'.compile.log')).open('w') as f:
            r=subprocess.run(compilecmd,cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=args.timeout)
        cs=time.monotonic()-ts
        if r.returncode:raise RuntimeError('compile exit '+str(r.returncode))
        txt=(logs/(n+'.compile.log')).read_text()
        ax=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',txt,re.S)
        seen=len(ax)+txt.count('does not depend on any axioms')
        names={x.strip() for a in ax for x in a.split(',') if x.strip()}
        if seen<m['audits'] or names-{'propext','Classical.choice','Quot.sound'}:
            raise RuntimeError('axiom audit failed: '+repr((seen,m['audits'],names)))
        ts=time.monotonic()
        with (logs/(n+'.replay.log')).open('w') as f:
            r=subprocess.run([checker,prefix+n],cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=args.timeout)
        rs=time.monotonic()-ts
        if r.returncode:raise RuntimeError('replay exit '+str(r.returncode))
        rec=dict(status='VERIFIED',inputs=inputs,olean=digest(o),compile_exit=0,replay_exit=0,
                 audit_ok=True,axioms=sorted(names),audited=seen,compile_s=round(cs,3),
                 replay_s=round(rs,3),kind=m['kind'],rows=m.get('rows',0),new_rows=m.get('new_rows',0))
        rec['receipt_id']=stable(rec)
        temp=rcpath(n).with_suffix('.tmp')
        temp.write_text(json.dumps(rec,sort_keys=True,indent=2)+'\n');temp.replace(rcpath(n))
        return rec
    except Exception as e:
        o.unlink(missing_ok=True)
        print(json.dumps(dict(module=n,status='FAILED',error=str(e))),flush=True)
        if (logs/(n+'.compile.log')).exists():
            print((logs/(n+'.compile.log')).read_text()[-6000:],flush=True)
        raise
# Receipt recovery validates the complete dependency DAG, not a progress cursor.
# Canonical membership and initial legacy IDs are read from the frozen archive.
with (out/'ids.tsv').open() as f:
    idrows=list(csv.DictReader(f,delimiter='\t'))
ids=[int(r['code']) for r in idrows]
legacy={int(r['code']) for r in idrows if r['legacy']=='1'}
assert len(ids)==98668 and ids==sorted(set(ids)) and len(legacy)==640
meta=json.loads((out/'manifest.json').read_text())
for name,expected_hash in meta['data'].items():
    if digest(out/name)!=expected_hash:
        raise RuntimeError('canonical archive changed: '+name)
validate_plan_archive(plan, idrows, out/'archive.tsv', meta, srcpath)
def recover():
    known={}
    def visit(n):
        if n in known:return known[n]
        if any(visit(d) is None for d in modules[n]['deps']):return None
        r=valid(n,known)
        if r:known[n]=r
        return r
    for n in modules:visit(n)
    return known
def persist_state():
    known=recover()
    covered=set(legacy); num=int(meta['old_value']); used=[]
    # Only production block receipts count toward coverage. Benchmarks alone
    # are never added as overlapping numerical samples.
    for n,m in sorted(modules.items()):
        if m['kind']!='block' or n not in known:continue
        lo=bisect.bisect_right(ids,m['lo']);hi=bisect.bisect_right(ids,m['hi'])
        selected=set(ids[lo:hi])-legacy
        assert len(ids[lo:hi])==m['rows'] and len(selected)==m['new_rows']
        assert not covered.intersection(selected)
        covered.update(selected);num+=int(m['value']);used.append(n)
    remaining=set(ids)-covered
    assert len(covered)+len(remaining)==len(ids)
    assert num<=int(meta['integer_target'])
    for name,vals in [('verified_ids.txt',covered),('pending_ids.txt',remaining)]:
        dest=out/name;tmp=dest.with_suffix('.tmp')
        tmp.write_text(''.join(str(i)+'\n' for i in sorted(vals)));tmp.replace(dest)
    b=[]
    for n in plan['benchmarks']:
        if n not in known:continue
        r=known[n];sec=r['compile_s']+r['replay_s']
        b.append(dict(module=n,rows=r['rows'],new_rows=r['new_rows'],
            compile_s=r['compile_s'],replay_s=r['replay_s'],
            rows_per_second=round(r['new_rows']/sec,5)))
    state=dict(verified_ids=len(covered),pending_ids=len(remaining),
       verified_blocks=used,certified_block_numerator=str(num),
       verified_log_pairs=meta['already_checked_log_pairs']+sum(modules[n]['keys'] for n in known if modules[n]['kind']=='log' and not modules[n].get('legacy')),
       verified_shapes=sum(modules[n]['keys'] for n in known if modules[n]['kind']=='shape'),
       benchmarks=b,chosen_chunk=max(b,key=lambda x:x['rows_per_second'])['rows'] if len(b)==4 else None,
       final_kernel_verified=plan['final'] in known,
       status='COMPLETE' if plan['final'] in known else 'CHECKPOINT')
    tmp=out/'state.tmp';tmp.write_text(json.dumps(state,indent=2,sort_keys=True)+'\n');tmp.replace(out/'state.json')
    print(json.dumps(state,indent=2),flush=True)
    return known
start=time.monotonic();done=recover()
if args.state_only:
    persist_state();raise SystemExit(0)
def build(names,jobs):
    wanted=closure(names); pending=wanted-set(done); active={}
    failed=False
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or active:
            progress=False
            for n in sorted(pending):
                if not all(d in done for d in modules[n]['deps']):continue
                r=valid(n,done)
                if r:
                    done[n]=r;pending.remove(n);progress=True
                    print(json.dumps(dict(module=n,status='REUSED')),flush=True)
                elif not failed and len(active)<jobs and time.monotonic()-start<args.budget:
                    inp=expected(n,done)
                    pending.remove(n);active[pool.submit(run,n,inp)]=n;progress=True
            if active:
                fin,_=cf.wait(active,timeout=1,return_when=cf.FIRST_COMPLETED)
                for f in fin:
                    n=active.pop(f)
                    try:
                        rec=f.result();done[n]=rec
                        print(json.dumps(dict(module=n,status='VERIFIED',compile_s=rec['compile_s'],
                            replay_s=rec['replay_s'],rows=rec['rows'],new_rows=rec['new_rows'])),flush=True)
                    except Exception:failed=True
                    persist_state()
            elif not progress:
                if failed or time.monotonic()-start>=args.budget:break
                raise RuntimeError('dependency scheduling stalled')
    if failed:
        persist_state();raise SystemExit(1)
    return not pending
target=args.target
if target=='bench-deps':
    build(sorted({d for b in plan['benchmarks'] for d in modules[b]['deps']}),args.jobs)
elif target=='bench':
    # Earlier benchmark dependencies are a subset of later ones; certify
    # each requested size as soon as its own dependencies are ready.
    for b in plan['benchmarks']:
        if not build([b],args.jobs):break
elif target=='all':
    build([plan['final']],args.jobs)
elif target=='logs':
    build([n for n,m in modules.items() if m['kind']=='log'],args.jobs)
else:
    build(target.split(','),args.jobs)
bench=[]
for n in plan['benchmarks']:
    r=read_receipt(n)
    if r and n in done:
        sec=r['compile_s']+r['replay_s']
        bench.append(dict(module=n,rows=r['rows'],new_rows=r['new_rows'],
          compile_s=r['compile_s'],replay_s=r['replay_s'],rows_per_second=round(r['new_rows']/sec,5)))
best=max(bench,key=lambda b:b['rows_per_second']) if len(bench)==4 else None
persist_state()
print(json.dumps(dict(status='COMPLETE' if target=='all' and plan['final'] in done else 'CHECKPOINT',
  verified_this_run=len(done),benchmarks=bench,chosen_chunk=best['rows'] if best else None,
  elapsed_s=round(time.monotonic()-start,3)),indent=2),flush=True)

