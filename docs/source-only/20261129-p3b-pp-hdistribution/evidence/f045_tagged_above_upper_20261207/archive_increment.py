"""Archive real incremental objects and verify an independent extraction."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

w = Path(sys.argv[1]).resolve()
manifest_path = w / "source-object-manifest.json"
manifest = json.loads(manifest_path.read_text())
paths = []
for item in manifest["modules"]:
    name = item["name"]
    paths.append(w / "src" / "ImbalancedChen" / (name + ".lean"))
    paths.extend(w / obj["file"] for obj in item["objects"])
    paths.extend(w / "logs" / item[k] for k in ("compile_log", "kernel_log"))
paths.extend(w / rel for rel in (
    "src/AuditUpper.lean", "src/upper-closure.json",
    "src/upper-project-edges.json", "module-plan.json",
    "validate_targets.py", "archive_increment.py", "SCOPE_AUDIT.md",
    "logs/closure-audit.log", "lean-path.txt", "setup-record.json",
    "accepted-import-source-index.json", "accepted-import-source-bindings.json",
    "ADMISSION.md", "REUSE_RECORD.json", "ROOT_CONSUMPTION.json", "RUN_RECEIPTS.json", "borrowed-object-match.json",
    "borrowed-same-rho-binding.json", "borrowed-same-rho-verification-receipt.json",
    "borrowed-same-rho-ordered-lean-path.txt",
))
assert len(paths) == len(set(paths))
manifest["payload"] = {}
for path in paths:
    raw = path.read_bytes()
    manifest["payload"][str(path.relative_to(w))] = {
        "sha256": hashlib.sha256(raw).hexdigest(), "size": len(raw)}
manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
paths.append(manifest_path)
archive = w / "f045-tagged-above-upper-20261207.zip"
with zipfile.ZipFile(archive, "w", compression=zipfile.ZIP_DEFLATED,
                     compresslevel=9) as bundle:
    for path in paths:
        bundle.write(path, str(path.relative_to(w)))
restored = Path(tempfile.mkdtemp(prefix="restore-", dir=w))
with zipfile.ZipFile(archive) as bundle:
    assert bundle.testzip() is None
    bundle.extractall(restored)
for rel, expected in manifest["payload"].items():
    raw = (restored / rel).read_bytes()
    assert len(raw) == expected["size"]
    assert hashlib.sha256(raw).hexdigest() == expected["sha256"]

# Reuse only the unchanged import cache. Every selected target is a real
# extracted file, not a link to its original compilation location.
for source in (w / "lib").rglob("*"):
    if source.is_file():
        target = restored / "lib" / source.relative_to(w / "lib")
        if not target.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to(source.resolve())
for item in manifest["modules"]:
    for obj in item["objects"]:
        assert not (restored / obj["file"]).is_symlink()
tail = (w / "lean-path.txt").read_text().strip().split(os.pathsep)[1:]
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(restored / "lib")] + tail))
check = restored / "src" / "RestoreCheck.lean"
check.write_text(
    "import ImbalancedChen.P3BTaggedHighConductorUpperTerminal\n"
    "#print axioms ImbalancedChen.P3BWallPaidTerminal."
    "eventually_RealB_le_densityConstant_log_of_tagged_high_conductor_above\n")
log = w / "logs" / "restore-import.log"
with log.open("w") as out:
    run = subprocess.run([
        "/usr/bin/time", "-f", "elapsed=%e rss_kb=%M exit=%x",
        "/opt/lean/bin/lean", "-DElab.async=false", "-DwarningAsError=true",
        "RestoreCheck.lean",
    ], cwd=restored / "src", env=env, stdout=out, stderr=subprocess.STDOUT)
print(log.read_text(), flush=True)
if run.returncode:
    sys.exit(run.returncode)
raw = archive.read_bytes()
summary = {
    "archive_path": str(archive), "archive_sha256": hashlib.sha256(raw).hexdigest(),
    "archive_bytes": len(raw), "payload_count": len(paths),
    "source_module_count": len(manifest["modules"]),
    "object_count": sum(len(x["objects"]) for x in manifest["modules"]),
    "zip_integrity": "PASS", "all_payload_hashes": "PASS",
    "restore_import_exit_code": run.returncode, "restored_path": str(restored),
    "release_uploaded": False,
    "source_object_manifest": str(manifest_path),
    "closure": {k: v for k, v in manifest["closure"].items() if k != "project_modules"},
    "project_module_count": len(manifest["closure"]["project_modules"]),
}
(w / "archive-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary), flush=True)
