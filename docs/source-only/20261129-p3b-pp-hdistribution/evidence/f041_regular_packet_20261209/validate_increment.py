"""Bind two strict builds, replay their kernels serially, and audit consumption.

Usage: python3 validate_increment.py ACCEPTED_WORKSPACE
Queue this script with at least 8192 MiB. Only one leanchecker runs at a time;
accepted parent dependencies are reused without a source rebuild.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time


w = Path(sys.argv[1]).resolve()
modules = [
    "ImbalancedChen.Part3ActualRegularPacketAssembly",
    "RegularPacketApplicationCheck",
]
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
records = []
for module in modules:
    rel = module.replace(".", "/")
    source = w / "src" / (rel + ".lean")
    obj = w / "lib" / (rel + ".olean")
    ilean = w / "lib" / (rel + ".ilean")
    assert source.is_file() and not source.is_symlink()
    assert obj.is_file() and not obj.is_symlink()
    assert ilean.is_file() and not ilean.is_symlink()
    found = []
    for path in sorted(w.glob("*-records.json")):
        if path.name in {"compile-records.json", "kernel-records.json"}:
            continue
        data = json.loads(path.read_text())
        if not isinstance(data, list):
            continue
        for record in data:
            if (record.get("module") == module and record.get("exit_code") == 0
                    and record.get("source_sha256") == sha(source)
                    and record.get("object_sha256") == sha(obj)):
                found.append(record)
    assert found, "No strict source/object match for " + module
    record = found[-1]
    command = record["command"]
    assert "-DElab.async=false" in command and "-DwarningAsError=true" in command
    assert Path(command[command.index("-o") + 1]) == obj
    assert Path(command[command.index("-i") + 1]) == ilean
    records.append(record)
(w / "compile-records.json").write_text(json.dumps(records, indent=2) + "\n")
env = dict(os.environ, LEAN_PATH=(w / "lean-path.txt").read_text().strip())
(w / "logs").mkdir(exist_ok=True)
kernels = []
for module, strict in zip(modules, records):
    rel = module.replace(".", "/")
    obj = w / "lib" / (rel + ".olean")
    source = w / "src" / (rel + ".lean")
    assert sha(obj) == strict["object_sha256"] and sha(source) == strict["source_sha256"]
    log = w / "logs" / ("kernel-" + module + ".log")
    command = ["/usr/bin/time", "-f", "elapsed=%e rss_kb=%M exit=%x",
               "/opt/lean/bin/leanchecker", module]
    begin = time.monotonic()
    with log.open("w") as out:
        run = subprocess.run(command, cwd=w / "src", env=env,
                             stdout=out, stderr=subprocess.STDOUT, timeout=240)
    record = {
        "module": module, "command": command, "exit_code": run.returncode,
        "elapsed_seconds": time.monotonic() - begin, "log": str(log),
        "source_sha256": sha(source), "object_sha256": sha(obj),
        "execution_policy": "serial_kernel_replay_no_dependency_rebuild",
    }
    assert record["source_sha256"] == strict["source_sha256"]
    assert record["object_sha256"] == strict["object_sha256"]
    kernels.append(record)
    (w / "kernel-records.json").write_text(json.dumps(kernels, indent=2) + "\n")
    print(json.dumps(record), flush=True)
    print(log.read_text()[-2000:], flush=True)
    assert run.returncode == 0, module

log = w / "logs/audit-regular-packet.log"
command = ["/usr/bin/time", "-f", "elapsed=%e rss_kb=%M exit=%x",
           "/opt/lean/bin/lean", "-DElab.async=false", "-DwarningAsError=true",
           "AuditRegularPacket.lean"]
begin = time.monotonic()
with log.open("w") as out:
    run = subprocess.run(command, cwd=w / "src", env=env,
                         stdout=out, stderr=subprocess.STDOUT, timeout=360)
record = {"command": command, "exit_code": run.returncode,
          "elapsed_seconds": time.monotonic() - begin, "log": str(log),
          "audit_source_sha256": sha(w / "src/AuditRegularPacket.lean")}
(w / "audit-record.json").write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(record), flush=True)
if run.returncode:
    print(log.read_text()[-20000:], flush=True)
else:
    closure = json.loads((w / "src/regular-packet-closure.json").read_text())
    print(json.dumps({k: v for k, v in closure.items() if k != "project_modules"}), flush=True)
    print("project_module_count=" + str(len(closure["project_modules"])), flush=True)
assert run.returncode == 0
for module, strict in zip(modules, records):
    rel = module.replace(".", "/")
    assert sha(w / "src" / (rel + ".lean")) == strict["source_sha256"]
    assert sha(w / "lib" / (rel + ".olean")) == strict["object_sha256"]
subprocess.run([sys.executable, str(w / "build_consumption.py"), str(w)], check=True)
