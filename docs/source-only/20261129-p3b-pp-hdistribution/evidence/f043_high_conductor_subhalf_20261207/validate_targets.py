"""Replay only this increment's targets against unchanged pinned imports."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

w = Path(sys.argv[1]).resolve()
plan = json.loads((w / "module-plan.json").read_text())
env = dict(os.environ, LEAN_PATH=(w / "lean-path.txt").read_text().strip())
for item in ([] if "--audit-only" in sys.argv else plan):
    name = item["name"]
    log = w / "logs" / ("kernel-" + name + ".log")
    print("KERNEL " + name, flush=True)
    with log.open("w") as out:
        run = subprocess.run([
            "/usr/bin/time", "-f", "elapsed=%e rss_kb=%M exit=%x",
            "/opt/lean/bin/leanchecker", "ImbalancedChen." + name,
        ], cwd=w / "src", env=env, stdout=out, stderr=subprocess.STDOUT)
    print(log.read_text(), flush=True)
    if run.returncode:
        sys.exit(run.returncode)

log = w / "logs" / "closure-audit.log"
print("TYPE_VALUE_CLOSURE", flush=True)
with log.open("w") as out:
    process = subprocess.Popen([
        "/usr/bin/time", "-f", "elapsed=%e rss_kb=%M exit=%x",
        "/opt/lean/bin/lean", "-DElab.async=false", "-DwarningAsError=true",
        "AuditSubhalf.lean",
    ], cwd=w / "src", env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    for line in process.stdout:
        out.write(line)
        out.flush()
        print(line, end="", flush=True)
    code = process.wait()
if code:
    sys.exit(code)

closure = json.loads((w / "src" / "subhalf-closure.json").read_text())
assert not closure["unresolved"]
assert set(closure["axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
base = "docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/"
modules = []
for item in plan:
    name = item["name"]
    source = w / "src" / "ImbalancedChen" / (name + ".lean")
    raw = source.read_bytes()
    assert "exit=0" in (w / "logs" / item["compile_log"]).read_text()
    assert "exit=0" in (w / "logs" / ("kernel-" + name + ".log")).read_text()
    row = dict(item)
    row.update({
        "module": "ImbalancedChen." + name,
        "source_repo_path": base + name + ".lean",
        "source_sha256": hashlib.sha256(raw).hexdigest(),
        "source_git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
        "kernel_log": "kernel-" + name + ".log",
        "objects": [],
    })
    for ext in ("olean", "ilean"):
        obj = w / "lib" / "ImbalancedChen" / (name + "." + ext)
        assert obj.is_file() and not obj.is_symlink()
        data = obj.read_bytes()
        row["objects"].append({"file": str(obj.relative_to(w)),
            "sha256": hashlib.sha256(data).hexdigest(), "size": len(data)})
    modules.append(row)
manifest = {
    "schema": 1,
    "base_commit": "edc0dcb35cffb8dc3da64c74e9649ccf7e8973d9",
    "branch": "codex/line-b-m001-actual-s1-20261201",
    "lean": subprocess.check_output(["/opt/lean/bin/lean", "--version"], text=True).strip(),
    "mathlib": "e4c91783ca8e6a7c693ae624ade32fd22d4e43c1",
    "goldbach": "09b97db5764ade1246bfb77206baa1b124760958",
    "scope": "19 increment targets over unchanged pinned accepted imports",
    "whole_transitive_kernel_replay": False,
    "full_project_fresh_build": False,
    "parent_archive": "f043-low-high-conductor-20261207.zip",
    "parent_archive_sha256": "84088adce3094a607e7f1501b5260e2688a2d4894714f815186a19c531d6c246",
    "modules": modules,
    "closure": closure,
}
(w / "source-object-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(json.dumps({"manifest_modules": len(modules), "objects": 2*len(modules),
    "closure_visited": closure["visited"], "axioms": closure["axioms"]}), flush=True)
