#!/usr/bin/env python3
"""Resumable G19 verification runner; no theorem is accepted without both builds.

A successful receipt binds source, direct imported object hashes, pinned
toolchain/context, object and both logs. Existing overlay dependencies are
explicit; this does not claim a clean full-repository rebuild.
"""
from pathlib import Path
import argparse,concurrent.futures as cf,fcntl,hashlib,json,os,re,shutil,signal,subprocess,time
import g19_generate as gen
ALLOWED={"propext","Classical.choice","Quot.sound"}
COMMON=["P2OriginalSaving19RowCertificate","P2OriginalSaving19CellSoundness","P2OriginalSaving19FiniteCheck","P2OriginalSaving19PackedRowCertificate","P2OriginalSaving19SequentialCheck"]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,data):
    p.parent.mkdir(parents=True,exist_ok=True)
    tmp=p.with_suffix(f".{os.getpid()}.tmp");tmp.write_text(json.dumps(data,indent=2)+"\n");os.replace(tmp,p)
def command(args,log,timeout,env,memory_mib):
    start=time.monotonic()
    with open(log,"wb") as f:
        proc=subprocess.Popen(args,stdout=f,stderr=subprocess.STDOUT,env=env,start_new_session=True)
        timedout=False;memory_hit=False;sampled_peak=0
        while True:
            pid,status,ru=os.wait4(proc.pid,os.WNOHANG)
            if pid:break
            try:
                rss=int(re.search(r"^VmRSS:\s+(\d+)",Path(f"/proc/{proc.pid}/status").read_text(),re.M).group(1))
                sampled_peak=max(sampled_peak,rss)
            except (OSError,AttributeError):rss=0
            if rss>memory_mib*1024 or time.monotonic()-start>timeout:
                memory_hit=rss>memory_mib*1024;timedout=not memory_hit
                try:os.killpg(proc.pid,signal.SIGKILL)
                except ProcessLookupError:pass
                pid,status,ru=os.wait4(proc.pid,0);break
            time.sleep(.15)
        proc.returncode=os.waitstatus_to_exitcode(status)
    return {"exit":proc.returncode,"timeout":timedout,"memory_limit":memory_hit,"sampled_peak_rss_kib":sampled_peak,"seconds":round(time.monotonic()-start,3),"peak_rss_kib":ru.ru_maxrss}
class Runner:
    def __init__(self,a):
        self.a=a;self.root=a.root.resolve();self.lib=a.lib.resolve()
        self.logs=self.root/"g19-validation";self.logs.mkdir(exist_ok=True)
        self.env=dict(os.environ);self.env["LEAN_PATH"]=a.lean_path_file.read_text().strip()
        self.version=subprocess.check_output(["lean","--version"],env=self.env,text=True).strip()
        assert "4.33.0-rc1" in self.version,self.version
        self.import_paths=[Path(x) for x in self.env["LEAN_PATH"].split(os.pathsep) if x]
        assert self.lib in [p.resolve() for p in self.import_paths],"lib must be on pinned LEAN_PATH"
    def imports(self,source):
        ans={}
        for name in re.findall(r"^import\s+(\S+)",source,re.M):
            rel=Path(*name.split(".")).with_suffix(".olean")
            p=next((p/rel for p in self.import_paths if (p/rel).is_file()),None)
            if p is None:raise FileNotFoundError(f"missing import {name}")
            ans[name]={"path":str(p.resolve()),"sha256":sha(p)}
        return ans
    def run(self,name,force=False,role="proof"):
        q=self.logs/name;q.mkdir(exist_ok=True)
        lock=open(q/"lock","a");fcntl.flock(lock,fcntl.LOCK_EX)
        try:return self._run(name,q,force,role)
        finally:fcntl.flock(lock,fcntl.LOCK_UN);lock.close()
    def _run(self,name,q,force,role):
        src=self.root/"ImbalancedChen"/(name+".lean");obj=self.lib/"ImbalancedChen"/(name+".olean")
        norm=q/"normal.log";replay=q/"kernel.log";receipt=q/"receipt.json"
        source=src.read_text()
        # The published shared and generated proof sources are subject to the same screen.
        if re.search(r"^\s*(axiom|unsafe)\b|\b(sorry|admit|native_decide)\b",source,re.M):
            return {"module":name,"status":"FORBIDDEN_SOURCE","role":role}
        try: imports=self.imports(source)
        except FileNotFoundError as e:
            r={"module":name,"status":"BLOCKED_IMPORT","error":str(e),"role":role};save(receipt,r);return r
        key={"source_sha256":sha(src),"imports":imports,"lean":self.version,"mathlib":self.a.mathlib,
             "lean_path_sha256":sha(self.a.lean_path_file),"role":role}
        budget={"phase_timeout":self.a.phase_timeout,"worker_memory_mib":self.a.worker_memory_mib}
        if not force and receipt.exists():
            r=json.loads(receipt.read_text())
            if r.get("key")==key:
                if r.get("status")=="PASS" and obj.exists() and norm.exists() and replay.exists() and r.get("olean_sha256")==sha(obj) and r.get("normal_log_sha256")==sha(norm) and r.get("kernel_log_sha256")==sha(replay):
                    print("RESUME_PASS",name,flush=True);return {**r,"resumed":True}
                if r.get("status","").startswith(("TIMEOUT_","MEMORY_LIMIT_")) and r.get("resource_budget")==budget:
                    print("RESUME_RESOURCE_FAILURE",name,flush=True);return {**r,"resumed":True}
        if shutil.disk_usage(self.lib).free<self.a.min_free_mib*1024**2:
            r={"module":name,"status":"DISK_GUARD","key":key};save(receipt,r);return r
        obj.parent.mkdir(parents=True,exist_ok=True)
        tmp=obj.with_name(obj.stem+".pending.olean")
        r={"module":name,"status":"RUNNING","key":key,"resource_budget":budget};save(receipt,r)
        print("START",name,flush=True)
        r["normal"]=command(["lean","-j1","--root="+str(self.root),"-o",str(tmp),str(src)],norm,self.a.phase_timeout,self.env,self.a.worker_memory_mib)
        if r["normal"]["exit"]!=0 or not tmp.exists():
            r["status"]="MEMORY_LIMIT_NORMAL" if r["normal"]["memory_limit"] else "TIMEOUT_NORMAL" if r["normal"]["timeout"] else "FAIL_NORMAL"
            if tmp.exists():tmp.unlink()
        else:
            os.replace(tmp,obj)
            r["kernel"]=command(["leanchecker","--verbose","ImbalancedChen."+name],replay,self.a.phase_timeout,self.env,self.a.worker_memory_mib)
            normal_text=norm.read_text(errors="replace");kernel_text=replay.read_text(errors="replace")
            audits={n:[x.strip() for x in s.split(",") if x.strip()]
                    for n,s in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",normal_text)}
            for n in re.findall(r"'([^']+)' does not depend on any axioms",normal_text):audits[n]=[]
            expected=re.findall(r"^#print axioms\s+(\S+)",source,re.M)
            observed=all(any(n==x or n.endswith("."+x) for n in audits) for x in expected)
            r["audits"]=audits;r["expected_audits"]=expected
            valid=bool(expected) and observed and all(set(v)<=ALLOWED for v in audits.values())
            if r["kernel"]["exit"]!=0 or "replaying ImbalancedChen."+name not in kernel_text:
                r["status"]="MEMORY_LIMIT_KERNEL" if r["kernel"]["memory_limit"] else "TIMEOUT_KERNEL" if r["kernel"]["timeout"] else "FAIL_KERNEL"
            elif not valid or re.search(r"\bsorryAx\b|\berror:",normal_text+kernel_text):
                r["status"]="FAIL_AUDIT"
            elif sha(src)!=key["source_sha256"] or self.imports(source)!=imports:
                r["status"]="INPUT_CHANGED"
            else:
                r["status"]="PASS";r["olean_sha256"]=sha(obj)
            if r["status"]!="PASS" and obj.exists():obj.unlink()
        if norm.exists():r["normal_log_sha256"]=sha(norm)
        if replay.exists() and "kernel" in r:r["kernel_log_sha256"]=sha(replay)
        save(receipt,r)
        print("RESULT",name,r["status"],json.dumps({"normal":r.get("normal"),"kernel":r.get("kernel")}),flush=True)
        return r
    def pool(self,names,force=False,role="proof"):
        with cf.ThreadPoolExecutor(max_workers=self.a.workers) as ex:
            futures={ex.submit(self.run,n,force,role):n for n in names};out={}
            for f in cf.as_completed(futures):
                n=futures[f]
                try:out[n]=f.result()
                except Exception as e:out[n]={"module":n,"status":"RUNNER_EXCEPTION","error":repr(e)}
            return out
def ok(r):return r.get("status")=="PASS"
def main(generator=gen,common=COMMON,engine="original"):
    gen=generator
    p=argparse.ArgumentParser()
    for s in ["root","lib","lean-path-file","witness-root","gate-source"]:p.add_argument("--"+s,type=Path,required=True)
    p.add_argument("--mathlib",default="e4c91783ca8e6a7c693ae624ade32fd22d4e43c1")
    p.add_argument("--cells",default="all");p.add_argument("--batch-size",type=int,default=32)
    p.add_argument("--min-batch-size",type=int,default=1);p.add_argument("--workers",type=int,default=2);p.add_argument("--phase-timeout",type=int,default=120)
    p.add_argument("--worker-memory-mib",type=int,default=10000);p.add_argument("--aggregate-memory-mib",type=int,default=24000);p.add_argument("--min-free-mib",type=int,default=384);p.add_argument("--mode",choices=["bench","full","smoke"],default="full")
    p.add_argument("--force",action="store_true");p.add_argument("--bench-sizes",default="32,64,128,256")
    a=p.parse_args();assert 1<=a.workers<=4 and a.batch_size>0 and 1<=a.min_batch_size<=a.batch_size and a.worker_memory_mib>0
    assert a.aggregate_memory_mib>=a.worker_memory_mib+1500,"reserve worker overhead"
    a.workers=min(a.workers,(a.aggregate_memory_mib-1500)//a.worker_memory_mib)
    R=Runner(a);cells=gen.load_all(a.witness_root);sel=cells if a.cells=="all" else [cells[int(c)] for c in a.cells.split(",")]
    summary={"mode":a.mode,"engine":engine,"fresh_branch_build":False,"toolchain":R.version,"mathlib":a.mathlib,
             "cells":[c.metadata() for c in sel],"workers":a.workers,"worker_memory_mib":a.worker_memory_mib,"phase_timeout":a.phase_timeout,"modules":{},"completed_cell_endpoints":[]}
    summary_path=R.logs/((engine+"-" if engine!="original" else "")+a.mode+"-summary.json")
    def record(results):
        summary["modules"].update(results);save(summary_path,summary)
    if a.mode=="full" and hasattr(gen,"disk_preflight"):
        summary["disk_preflight"]=gen.disk_preflight(a,sel);record({})
        if not summary["disk_preflight"]["pass"]:
            summary["status"]="BLOCKED_DISK_PREFLIGHT";record({})
            print("SUMMARY",summary_path,flush=True)
            raise SystemExit(2)
    # Common proof suppliers are freshly built/replayed if their exact receipts are missing.
    for n in common:
        r=R.run(n,False,"shared");record({n:r})
        if not ok(r):raise SystemExit("common supplier failed: "+n)
    for C in sel:
        bank=gen.gen_bank(a.root,C);b=R.run(bank,False,"bank");record({bank:b})
        if not ok(b):continue
        if a.mode=="bench":
            names=[];sizes=[int(x) for x in a.bench_sizes.split(",")]
            for size in sizes:
                if size<=C.nr:names.append(gen.gen_batch(a.root,C,0,size,bench=True))
            # Benchmark results are separate from mathematical progress.
            record(R.pool(names,a.force,"benchmark"))
            continue
        if a.mode=="smoke":
            # Generation test only: first and last actual row, no completion credit.
            names=[gen.gen_batch(a.root,C,0,1),gen.gen_batch(a.root,C,C.nr-1,C.nr)]
            summary.setdefault("smoke_generated",[]).extend(names);record({});continue
        try:
            gates=gen.gen_gates(a.root,C,a.gate_source)
            L=gen.prepare_lift(C);lift=gen.gen_lift(a.root,C,L)
        except Exception as e:
            summary.setdefault("generation_failures",{})[str(C.c)]=repr(e);record({});continue
        deps=R.pool([gates,lift],a.force,"geometry");record(deps)
        if not ok(deps[lift]):continue
        # On resource failures only, split into disjoint child ranges. A
        # failed parent never contributes proof credit; mathematical or
        # elaboration failures stay isolated and are reported, not weakened.
        pending=[(start,min(C.nr,start+a.batch_size)) for start in range(0,C.nr,a.batch_size)]
        batches=[];results={}
        while pending:
            wave=[]
            for a0,b in pending:
                try:wave.append((a0,b,gen.gen_batch(a.root,C,a0,b,lift=L)))
                except Exception as e:
                    n=C.name+f"GenerationFailed{a0:04}To{b-1:04}"
                    r={"module":n,"status":"GENERATION_FAILURE","error":repr(e)}
                    batches.append((a0,b,n));results[n]=r;record({n:r})
            pending=[]
            checked=R.pool([n for _,_,n in wave],a.force,"row-lift-batch");record(checked)
            for lo,hi,n in wave:
                r=checked[n]
                resource=r["status"].startswith(("TIMEOUT_","MEMORY_LIMIT_"))
                if resource and hi-lo>a.min_batch_size:
                    mid=(lo+hi)//2
                    pending.extend([(lo,mid),(mid,hi)])
                    print("SPLIT_RESOURCE",C.c,lo,hi,mid,flush=True)
                else:
                    batches.append((lo,hi,n));results[n]=r
        batches.sort()
        assert batches and batches[0][0]==0 and batches[-1][1]==C.nr
        assert all(batches[i][1]==batches[i+1][0] for i in range(len(batches)-1))
        summary.setdefault("verified_rows",{})[str(C.c)]=sum(b-a0 for a0,b,n in batches if ok(results[n]))
        summary.setdefault("terminal_ranges",{})[str(C.c)]=[{"lo":a0,"hi":b,"module":n,"status":results[n]["status"]} for a0,b,n in batches]
        record({})
        if ok(deps[gates]) and all(ok(results[n]) for _,_,n in batches):
            endpoint=gen.gen_endpoint(a.root,C,batches)
            r=R.run(endpoint,a.force,"cell-endpoint");record({endpoint:r})
            if ok(r):summary["completed_cell_endpoints"].append(C.c)
        record({})
    if a.mode=="full" and sorted(summary["completed_cell_endpoints"])==list(range(13)):
        n=gen.gen_global(a.root,cells);record({n:R.run(n,a.force,"global-endpoint")})
    summary["completed_rows_credit"]=sum(summary.get("verified_rows",{}).values()) if a.mode=="full" else 0
    if a.mode=="full":
        expected=sorted(c.c for c in sel)
        complete=sorted(summary["completed_cell_endpoints"])==expected
        if expected==list(range(13)):
            complete=complete and any(k.endswith("FullEndpoint") and ok(r) for k,r in summary["modules"].items())
        summary["status"]="PASS" if complete else "INCOMPLETE"
    record({})
    print("SUMMARY",summary_path,flush=True)
    if a.mode=="full" and summary["status"]!="PASS":
        raise SystemExit(2)

if __name__=="__main__":main()
