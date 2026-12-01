#!/usr/bin/env python3
"""Restore a pinned cache, then perform a fresh local import and kernel replay."""
import argparse,hashlib,json,os,re,shutil,subprocess,tarfile,tempfile
from pathlib import Path,PurePosixPath

def sha(b):return hashlib.sha256(b).hexdigest()
def run(cmd,cwd=None):return subprocess.check_output(cmd,cwd=cwd,text=True).strip()
def digest(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        while b:=f.read(1024*1024):h.update(b)
    return h.hexdigest()
def put(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():
        if not p.is_file() or sha(p.read_bytes())!=sha(b):raise SystemExit(f"Existing file differs; refusing overwrite: {p}")
        return
    with tempfile.NamedTemporaryFile(dir=p.parent,delete=False) as f:
        f.write(b);tmp=Path(f.name)
    tmp.replace(p)
def check_rel(n):
    p=PurePosixPath(n)
    if p.is_absolute() or '..' in p.parts or '\\' in n or not p.parts:raise SystemExit(f"Invalid archive path {n}")
def main():
    p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--runtime',type=Path,required=True);p.add_argument('--cache-ref',required=True)
    a=p.parse_args();repo=a.repo.resolve();root=a.runtime.resolve()
    if root==repo or repo in root.parents or root in repo.parents:raise SystemExit("Runtime must be separate from Git worktree")
    ref=run(['git','-C',str(repo),'rev-parse',a.cache_ref+'^{commit}'])
    def blob(ref,path):return subprocess.check_output(['git','-C',str(repo),'show',ref+':'+path])
    m=json.loads(blob(ref,'CACHE_MANIFEST.json'))
    assert m['schema']=='g19-local-object-cache-v1'
    original=json.loads(blob(m['bootstrap_commit'],'verification/p1a-line-a-20261130/g19-automation/local/G19_LOCAL_MANIFEST.json'))
    assert original['source_commit']==m['source_commit']
    assert len(original['modules'])==m['project_module_count']==252
    assert original['rows']==28918 and original['q96_total']==283388722705335806564439
    if (repo/'lean-toolchain').read_text().strip()!=m['lean_toolchain']:raise SystemExit("Lean toolchain mismatch")
    for pkg in ('mathlib','goldbach','LeanArchitect'):
        if run(['git','-C',str(repo/'.lake/packages'/pkg),'rev-parse','HEAD'])!=m[pkg]:raise SystemExit(f"Package pin mismatch: {pkg}")
    for n,h in m['source_hashes'].items():
        check_rel(n);q=repo/'.lake/packages'/n
        if not q.is_file() or digest(q)!=h:raise SystemExit(f"Dependency source hash mismatch: {q}")
    lean=Path(run(['elan','which','lean'],repo));checker=lean.with_name('leanchecker')
    if m['lean_commit'] not in run([str(lean),'--version'],repo) or not checker.is_file():raise SystemExit("Lean/leanchecker mismatch")
    # Correct the two nested module paths without deleting the previous bootstrap copies.
    for n,r in original['modules'].items():
        b=blob(original['source_commit'],r['source_path'])
        if sha(b)!=r['source_sha256']:raise SystemExit(f"Project source mismatch: {n}")
        q=root/'ImbalancedChen'/Path(*n.split('.')).with_suffix('.lean')
        put(q,b)
    for n,r in original['witnesses'].items():
        q=root/'witnesses'/n
        if not q.is_file() or q.stat().st_size!=r['bytes'] or digest(q)!=r['sha256']:raise SystemExit(f"Witness mismatch: {n}")
    lib=root/'lib';lib.mkdir(exist_ok=True)
    free=shutil.disk_usage(root).free
    if free<m['uncompressed_bytes']+m['archive_bytes']+256*1024**2:raise SystemExit("Insufficient runtime disk space")
    # Validate every archive chunk and reconstructed archive before extraction.
    with tempfile.TemporaryDirectory(prefix='cache-import-',dir=root) as tmp:
        tmp=Path(tmp);archive=tmp/'cache.tar.gz'
        with archive.open('wb') as f:
            for r in m['parts']:
                check_rel(r['name']);b=blob(ref,r['name'])
                if len(b)!=r['bytes'] or sha(b)!=r['sha256']:raise SystemExit(f"Cache chunk mismatch: {r['name']}")
                f.write(b)
        if archive.stat().st_size!=m['archive_bytes'] or digest(archive)!=m['archive_sha256']:raise SystemExit("Cache archive hash mismatch")
        seen=set();staging=tmp/'objects'
        with tarfile.open(archive,'r:gz') as t:
            for member in t:
                n=member.name;check_rel(n)
                if not member.isfile() or n in seen or n not in m['objects']:raise SystemExit(f"Unexpected member: {n}")
                r=m['objects'][n];b=t.extractfile(member).read()
                if len(b)!=r['bytes'] or sha(b)!=r['sha256']:raise SystemExit(f"Object hash mismatch: {n}")
                q=lib/n
                if q.exists() and (not q.is_file() or digest(q)!=r['sha256']):raise SystemExit(f"Different existing object: {q}")
                put(staging/n,b);seen.add(n)
        if seen!=set(m['objects']):raise SystemExit("Incomplete object archive")
        for n in sorted(seen):
            dest=lib/n;dest.parent.mkdir(parents=True,exist_ok=True)
            if not dest.exists():os.replace(staging/n,dest)
    paths=run(['lake','env','printenv','LEAN_PATH'],repo)
    env=dict(os.environ);env['PATH']=str(lean.parent)+os.pathsep+env.get('PATH','')
    env['LEAN_PATH']=os.pathsep.join(dict.fromkeys([str(lib)]+[str((repo/x).resolve()) if not Path(x).is_absolute() else x for x in paths.split(os.pathsep) if x]))
    (root/'lean-path.txt').write_text(env['LEAN_PATH']+'\n')
    # Independent replay on the real imported endpoint, not a cached success receipt.
    source=root/'LocalCacheSmoke.lean'
    put(source,b'import ImbalancedChen.G19ProdCell05Endpoint\n#print axioms ImbalancedChen.G19ProdCell05Endpoint.endpoint\n')
    def check(cmd,log):
        r=subprocess.run(cmd,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (root/log).write_bytes(r.stdout);print(r.stdout.decode(errors='replace'),end='')
        if r.returncode:raise SystemExit(r.returncode)
        return r.stdout.decode(errors='replace')
    text=check([str(lean),'-j1','-o',str(root/'LocalCacheSmoke.olean'),str(source)],'local-cache-import.log')
    ax=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)
    if not ax or not all(set(v.strip() for v in x[1].split(','))<={'propext','Classical.choice','Quot.sound'} for x in ax) or 'sorryAx' in text:raise SystemExit("Unexpected axiom audit")
    check([str(checker),'--verbose','ImbalancedChen.G19ProdCell05Endpoint'],'local-cache-kernel.log')
    result={'state':'LOCAL_CACHE_IMPORT_AND_ENDPOINT_REPLAY_PASS','cache_commit':ref,'source_commit':m['source_commit'],'object_files':len(m['objects']),'uncompressed_bytes':m['uncompressed_bytes'],'project_modules':252,'goldbach_modules':506,'proof_credit':0,'note':'Fresh replay of existing cell05 endpoint, not a fresh proof of all imported modules or a new cell.'}
    (root/'local-cache-result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
