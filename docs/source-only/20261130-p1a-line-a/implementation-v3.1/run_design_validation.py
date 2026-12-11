#!/usr/bin/env python3
"""Run only F031 V3.1 design validation. Never emits production modules.

Requires a local git checkout containing the manifest's pinned commit, and
the existing compiler workspace's Lean search path with historical objects.
Each result is explicit: strict exit, kernel exit, and axiom evidence.
A successful phase proves only the declarations actually in that phase.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])

def record(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n")
    tmp.replace(path)

def run(cmd, cwd, env, log, limit):
    t = time.monotonic()
    with log.open("wb") as f:
        try:
            rc = subprocess.run(cmd, cwd=cwd, env=env, stdout=f,
                                stderr=subprocess.STDOUT, timeout=limit).returncode
        except subprocess.TimeoutExpired:
            rc = 124
    return {"exit": rc, "seconds": round(time.monotonic()-t, 3),
            "log_sha256": sha(log)}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", type=Path, required=True)
    ap.add_argument("--manifest", type=Path,
                    default=HERE/"DESIGN_VALIDATION_MANIFEST_20261211.json")
    ap.add_argument("--lean-path-file", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--phase", choices=["generic","dfs260","root"], default="generic")
    ap.add_argument("--lean", default="/opt/lean/bin/lean")
    ap.add_argument("--leanchecker", default="/opt/lean/bin/leanchecker")
    ap.add_argument("--strict-timeout", type=int, default=180)
    ap.add_argument("--kernel-timeout", type=int, default=180)
    ap.add_argument("--memory-mib", type=int, default=8500)
    args = ap.parse_args()
    m = json.loads(args.manifest.read_text())
    repo = args.repo.resolve()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    src, lib = out/"src", out/"lib"
    src.mkdir(); lib.mkdir()
    phase_names = m["phases"][args.phase]
    if args.phase == "dfs260" or args.phase == "root":
        phase_names = m["phases"]["generic"] + phase_names
    env = dict(os.environ)
    paths = [Path(s).resolve() for s in args.lean_path_file.read_text().strip().split(":") if s]
    existing = [p for p in paths if p.is_dir()]
    env["LEAN_PATH"] = ":".join(map(str, [lib] + existing))
    version = subprocess.check_output([args.lean,"--version"], text=True)
    report = {"ref":m["ref"],"phase":args.phase,"version":version.strip(),
              "status":"IN_PROGRESS","production_allowed":False,
              "missing_search_paths":[str(p) for p in paths if not p.is_dir()],
              "historical_inputs":{},"modules":[]}
    result = out/"VALIDATION.json"
    record(result, report)
    def stop(msg):
        report.update(status="BLOCKED",blocker=msg)
        record(result,report)
        raise SystemExit(msg)
    if m["lean_version"] not in version:
        stop("Lean version mismatch")
    for name in m["reuse"]:
        matches = [p/(name+".olean") for p in existing if (p/(name+".olean")).is_file()]
        if not matches:
            stop("Missing historical object: "+name)
        hashes = [sha(p) for p in matches]
        if len(set(hashes)) != 1:
            stop("Ambiguous historical object: "+name)
        report["historical_inputs"][name] = {
            "path":str(matches[0]),"sha256":hashes[0],
            "provenance":"live object hash; compare against historical receipt"}
    record(result,report)
    seen = set(m["reuse"])
    # All source and dependency checks run before any Lean invocation.
    for entry in m["modules"]:
        name = entry["module"]
        if name not in phase_names:
            continue
        data = git(repo,"show",m["ref"]+":"+entry["path"])
        blob = hashlib.sha1(("blob "+str(len(data))+"\0").encode()+data).hexdigest()
        if blob != entry["blob"]:
            stop("Pinned source blob mismatch: "+name)
        actual = re.findall(r"^import ([^\n]+)$",data.decode(),flags=re.M)
        if actual != entry["imports"]:
            stop("Import list mismatch: "+name)
        for dep in actual:
            if dep.startswith("ImbalancedChen."):
                rel = Path(*dep.split(".")).with_suffix(".olean")
                if not any((p/rel).is_file() for p in existing):
                    stop("Missing original consumer object: "+dep)
            elif dep not in seen:
                stop("Unsatisfied draft import: "+dep)
        (src/(name+".lean")).write_bytes(data)
        seen.add(name)
    allowed = {"propext","Classical.choice","Quot.sound"}
    for entry in m["modules"]:
        name = entry["module"]
        if name not in phase_names:
            continue
        source = src/(name+".lean")
        obj = lib/(name+".olean")
        strictlog = out/(name+".strict.log")
        kernelog = out/(name+".kernel.log")
        r = {"module":name,"source_sha256":sha(source)}
        report["modules"].append(r)
        record(result,report)
        r["strict"] = run([args.lean,"-j1", "-M"+str(args.memory_mib),
            "-DwarningAsError=true","-DmaxRecDepth=20000","-DmaxHeartbeats=4000000",
            "--root="+str(src),"-o",str(obj),source.name], src,env,strictlog,args.strict_timeout)
        record(result,report)
        if r["strict"]["exit"] != 0 or not obj.is_file():
            stop("Strict compilation did not pass: "+name)
        r["object_sha256"] = sha(obj)
        printed = strictlog.read_text(errors="replace")
        expected = re.findall(r"^#print axioms ([^\n]+)$",source.read_text(),re.M)
        axioms = {}
        for decl in expected:
            pattern = re.escape("'"+decl+"'")
            match = re.search(pattern+r" depends on axioms: \[([^\]]*)\]",printed)
            empty = re.search(pattern+r" does not depend on any axioms",printed)
            if not match and not empty:
                stop("Missing axiom report: "+decl)
            axioms[decl] = [] if empty else [x.strip() for x in match.group(1).split(",") if x.strip()]
            if not set(axioms[decl]).issubset(allowed):
                stop("Non-whitelisted axiom: "+decl)
        r["axioms"] = axioms
        r["kernel"] = run([args.leanchecker,"-v",name],lib,env,kernelog,args.kernel_timeout)
        record(result,report)
        if r["kernel"]["exit"] != 0:
            stop("Independent kernel validation did not pass: "+name)
        r["status"] = "STRICT_AND_KERNEL_ACCEPTED_DESIGN_MODULE"
        record(result,report)
    report["status"] = "DESIGN_PHASE_VALIDATED"
    report["remaining"] = "actual canonical suppliers, concrete row pilots and unconditional roots not discharged by this run"
    record(result,report)

if __name__ == "__main__":
    main()
