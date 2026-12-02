import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

root = Path.cwd()
lean_bin = Path("/workspace/toolchains/lean-4.33.0-rc1-linux/bin")
env = dict(os.environ, LEAN_PATH=(root / "ordered_lean_path.txt").read_text().strip())
env["PATH"] = f"{lean_bin}:{env['PATH']}"
def sha(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()
checks = []
def run(label, args, source=None, obj=None):
    out = root / f"{label}.log"
    start = time.monotonic()
    with out.open("w") as file:
        process = subprocess.run(args, env=env, stdout=file, stderr=subprocess.STDOUT,
                                 timeout=240 if args[0] == "leanchecker" else 90, check=False)
    checks.append({
        "name": label, "command": args, "exit_code": process.returncode,
        "elapsed_seconds": round(time.monotonic() - start, 3),
        "source_sha256": sha(source) if source else None,
        "object_sha256": sha(obj) if obj and obj.is_file() else None,
        "log_sha256": sha(out),
    })
    print(label, process.returncode, flush=True)
    (root / "real_k_i_endpoint_verification_receipts.json").write_text(json.dumps(checks, indent=2) + "\n")
    if process.returncode:
        print(out.read_text())
        process.check_returncode()

modules = ["Part3ActualGeneralKRightEndpoint", "Part3RealOrderIGrowthExclusion"]
if "--replay-only" in sys.argv:
    checks = json.loads((root / "real_k_i_endpoint_verification_receipts.json").read_text())[:3]
    assert [item["name"] for item in checks] == [
        "compile_" + modules[0], "compile_" + modules[1], "audit_real_k_i_endpoint"
    ]
    for module, check in zip(modules, checks[:2]):
        assert check["exit_code"] == 0
        assert check["source_sha256"] == sha(Path("ImbalancedChen") / f"{module}.lean")
        assert check["object_sha256"] == sha(Path("lib/ImbalancedChen") / f"{module}.olean")
        assert check["log_sha256"] == sha(root / f"compile_{module}.log")
    assert checks[2]["exit_code"] == 0
    assert checks[2]["source_sha256"] == sha(root / "AuditRealKIEndpoint.lean")
    assert checks[2]["log_sha256"] == sha(root / "audit_real_k_i_endpoint.log")
else:
    for module in modules:
        source = Path("ImbalancedChen") / f"{module}.lean"
        obj = Path("lib/ImbalancedChen") / f"{module}.olean"
        run("compile_" + module, ["lean", "-j1", "-DwarningAsError=true", "-o", str(obj), str(source)], source, obj)
    audit = "AuditRealKIEndpoint.lean"
    run("audit_real_k_i_endpoint", ["lean", "-j1", "-DwarningAsError=true", audit], audit)
for module in modules:
    source = Path("ImbalancedChen") / f"{module}.lean"
    obj = Path("lib/ImbalancedChen") / f"{module}.olean"
    run("kernel_" + module, ["leanchecker", "--verbose", f"ImbalancedChen.{module}"], source, obj)
