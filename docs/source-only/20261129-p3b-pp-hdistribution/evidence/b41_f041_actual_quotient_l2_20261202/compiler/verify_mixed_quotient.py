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
def sha(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()
checks = []
def run(label, args, source=None, obj=None):
    out = root / f"{label}.log"
    start = time.monotonic()
    with out.open("w") as file:
        process = subprocess.run(args, env=env, stdout=file, stderr=subprocess.STDOUT,
                                 timeout=180, check=False)
    checks.append({
        "name": label, "command": args, "exit_code": process.returncode,
        "elapsed_seconds": round(time.monotonic() - start, 3),
        "source_sha256": sha(source) if source else None,
        "object_sha256": sha(obj) if obj and obj.is_file() else None,
        "log_sha256": sha(out),
    })
    print(label, process.returncode, flush=True)
    (root / "mixed_quotient_verification_receipts.json").write_text(json.dumps(checks, indent=2) + "\n")
    if process.returncode:
        print(out.read_text())
        process.check_returncode()

import sys
stage = sys.argv[1]
modules = ["Part3Gamma0CompactOrbitOverlap", "Part3CompactCuspParabolicTraceIdentity",
    "Part3CompactCuspParabolicL2", "Part3CompactCuspParabolicPairing"]
if stage in ("Geometry", "L2"):
    modules.append("Part3InfinityZeroActualQuotientGeometricAssembly")
if stage == "L2":
    modules.append("Part3InfinityZeroActualQuotientL2")
for module in modules:
    source = Path("ImbalancedChen") / f"{module}.lean"
    obj = Path("lib/ImbalancedChen") / f"{module}.olean"
    run("compile_" + module, ["lean", "-j1", "-o", str(obj), str(source)], source, obj)
audit = f"AuditMixedQuotient{stage}.lean"
run("audit_mixed_quotient_" + stage.lower(), ["lean", "-j1", audit], audit)
for module in modules:
    source = Path("ImbalancedChen") / f"{module}.lean"
    obj = Path("lib/ImbalancedChen") / f"{module}.olean"
    run("kernel_" + module, ["leanchecker", "--verbose", f"ImbalancedChen.{module}"], source, obj)
