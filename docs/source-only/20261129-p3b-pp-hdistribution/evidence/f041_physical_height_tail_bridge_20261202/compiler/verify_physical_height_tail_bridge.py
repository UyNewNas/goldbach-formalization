import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

root = Path.cwd()
lean_bin = Path("/workspace/toolchains/lean-4.33.0-rc1-linux/bin")
env = dict(os.environ, LEAN_PATH=(root / "ordered_lean_path.txt").read_text().strip())
env["PATH"] = f"{lean_bin}:{env['PATH']}"
replay_env = dict(env, LEAN_PATH=(root / "replay_lean_path.txt").read_text().strip())
def sha(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()
import sys
resume = "--resume" in sys.argv
receipt_path = root / "physical_height_tail_bridge_verification_receipts.json"
checks = [row for row in json.loads(receipt_path.read_text()) if row["exit_code"] == 0] if resume else []
def run(label, args, source=None, obj=None):
    out = root / f"{label}.log"
    previous = next((row for row in checks if row["name"] == label), None)
    if (previous and previous["command"] == args and source and previous["source_sha256"] == sha(source)
            and (not obj or (obj.is_file() and previous["object_sha256"] == sha(obj)))
            and out.is_file() and sha(out) == previous["log_sha256"]):
        print(label, "verified previous receipt", flush=True)
        return
    checks[:] = [row for row in checks if row["name"] != label]
    start = time.monotonic()
    with out.open("w") as file:
        process = subprocess.run(args, env=replay_env if args[0] == "leanchecker" else env,
                                 stdout=file, stderr=subprocess.STDOUT,
                                 timeout=180 if args[0] == "leanchecker" else 90, check=False)
    checks.append({
        "name": label, "command": args, "exit_code": process.returncode,
        "elapsed_seconds": round(time.monotonic() - start, 3),
        "source_sha256": sha(source) if source else None,
        "object_sha256": sha(obj) if obj and obj.is_file() else None,
        "log_sha256": sha(out),
    })
    print(label, process.returncode, flush=True)
    (root / "physical_height_tail_bridge_verification_receipts.json").write_text(json.dumps(checks, indent=2) + "\n")
    if process.returncode:
        print(out.read_text())
        process.check_returncode()

modules = ['Part3CuspCylinderMeasure', 'Part3PhysicalHeightTailMeasureBridge', 'Part3ActualHighStripCircleMeasure', 'Part3ActualHighStripNativeCylinderMeasure', 'Part3ActualHighStripNativeCylinderInverse']
for module in modules:
    source = Path("ImbalancedChen") / f"{module}.lean"
    obj = Path("lib/ImbalancedChen") / f"{module}.olean"
    run("compile_" + module, ["lean", "-j1", "-DwarningAsError=true", "-o", str(obj), str(source)], source, obj)
audit = "AuditPhysicalHeightTailBridge.lean"
run("audit_physical_height_tail_bridge", ["lean", "-j1", "-DwarningAsError=true", audit], audit)
for module in modules:
    source = Path("ImbalancedChen") / f"{module}.lean"
    obj = Path("lib/ImbalancedChen") / f"{module}.olean"
    run("kernel_" + module, ["leanchecker", "--verbose", f"ImbalancedChen.{module}"], source, obj)
