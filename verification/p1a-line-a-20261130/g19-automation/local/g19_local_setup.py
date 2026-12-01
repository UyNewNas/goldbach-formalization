#!/usr/bin/env python3
"""Isolate G19 sources and witnesses, preserving exact original hashes."""
from pathlib import Path
import argparse,hashlib,json,os,subprocess,tarfile,tempfile
def sha(b):return hashlib.sha256(b).hexdigest()
def run(cmd,cwd=None):return subprocess.check_output(cmd,cwd=cwd,text=True).strip()
def write_exact(p,b):
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():
        if p.read_bytes()!=b:raise SystemExit(f"Refusing to replace different existing file: {p}")
        return
    with tempfile.NamedTemporaryFile(dir=p.parent,delete=False) as t:
        t.write(b);tmp=Path(t.name)
    tmp.replace(p)
def unpack_verified(archive,entries,out):
    seen=set()
    with tarfile.open(archive,'r:*') as tar:
        for member in tar:
            n=member.name
            if not member.isfile() or n not in entries or n in seen:raise SystemExit(f"Unexpected archive member: {n}")
            r=entries[n]
            if member.size!=r['bytes']:raise SystemExit(f"Incorrect size: {n}")
            b=tar.extractfile(member).read()
            if sha(b)!=r['sha256']:raise SystemExit(f"Incorrect SHA256: {n}")
            write_exact(out/n,b);seen.add(n)
    if seen!=set(entries):raise SystemExit("Incomplete archive")
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--repo',type=Path,required=True)
    p.add_argument('--runtime',type=Path,required=True)
    a=p.parse_args();repo=a.repo.resolve();root=a.runtime.resolve()
    if root==repo or repo in root.parents or root in repo.parents:raise SystemExit("Use a separate runtime directory outside the repository")
    local=Path(__file__).resolve().parent
    m=json.loads((local/'G19_LOCAL_MANIFEST.json').read_text())
    if run(['git','-C',str(repo),'rev-parse','--show-toplevel'])!=str(repo):raise SystemExit("Repository root mismatch")
    if (repo/'lean-toolchain').read_text().strip()!=m['lean_toolchain']:raise SystemExit("Toolchain pin mismatch")
    for package,rev in [('mathlib',m['mathlib']),('goldbach',m['goldbach'])]:
        actual=run(['git','-C',str(repo/'.lake/packages'/package),'rev-parse','HEAD'])
        if actual!=rev:raise SystemExit(f"{package} pin mismatch: {actual}")
    lean=Path(run(['elan','which','lean'],repo))
    checker=lean.with_name('leanchecker')
    if not checker.is_file():raise SystemExit(f"Missing {checker}")
    if m['lean_commit'] not in run([str(lean),'--version'],repo):raise SystemExit("Lean compiler commit mismatch")
    root.mkdir(parents=True,exist_ok=True);lib=root/'lib';lib.mkdir(exist_ok=True)
    for n,r in m['modules'].items():
        b=subprocess.check_output(['git','-C',str(repo),'show',m['source_commit']+':'+r['source_path']])
        if sha(b)!=r['source_sha256']:raise SystemExit(f"Source hash mismatch: {n}")
        write_exact(root/'ImbalancedChen'/(n+'.lean'),b)
    w=local/m['witness_archive']['file']
    if w.stat().st_size!=m['witness_archive']['bytes'] or sha(w.read_bytes())!=m['witness_archive']['sha256']:raise SystemExit("Witness archive hash mismatch")
    unpack_verified(w,m['witnesses'],root/'witnesses')
    path=run(['lake','env','printenv','LEAN_PATH'],repo)
    paths=[str(lib)]+[str((repo/x).resolve()) if not Path(x).is_absolute() else x for x in path.split(os.pathsep) if x]
    (root/'lean-path.txt').write_text(os.pathsep.join(dict.fromkeys(paths))+'\n')
    gate=root/'ImbalancedChen/OriginalAscendingThirteenLiteralAffineRows.lean'
    if not gate.is_file():raise SystemExit("Missing original gate provider")
    missing=[]
    for n in m['external_imports']:
        rel=Path(*n.split('.')).with_suffix('.olean')
        if not any((Path(x)/rel).is_file() for x in paths) and not (lean.parent.parent/'lib/lean'/rel).is_file():missing.append(n)
    info={'state':'SOURCE_DATA_READY' if not missing else 'EXTERNAL_CACHE_INCOMPLETE','runtime':str(root),'source_commit':m['source_commit'],'sources':len(m['modules']),'witnesses':len(m['witnesses']),'rows':m['rows'],'external_objects_missing':missing,'lean':str(lean),'leanchecker':str(checker),'proof_credit':0}
    (root/'local-setup.json').write_text(json.dumps(info,indent=2)+'\n')
    print(json.dumps(info,indent=2))
    if missing:raise SystemExit("External object cache incomplete; restore missing dependencies before verifying G19.")
if __name__=='__main__':main()
