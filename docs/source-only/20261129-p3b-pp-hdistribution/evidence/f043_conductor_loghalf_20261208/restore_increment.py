"""Verify and import the B14 log-half increment against the unchanged accepted cache.

Usage: python3 restore_increment.py ARCHIVE NEW_DIRECTORY OLD_LEAN_PATH_FILE
Optional fourth argument: exact pinned Lean executable (default /opt/lean/bin/lean).
The archive is incremental: OLD_LEAN_PATH_FILE must name the already accepted
toolchain and dependency cache; this script does not download or rebuild it.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import zipfile

archive = Path(sys.argv[1]).resolve()
restored = Path(sys.argv[2]).resolve()
old_path_file = Path(sys.argv[3]).resolve()
lean = sys.argv[4] if len(sys.argv) > 4 else "/opt/lean/bin/lean"
assert not restored.exists(), "Use a fresh extraction directory"
old_roots = old_path_file.read_text().strip().split(os.pathsep)
assert old_roots and any(Path(p).is_dir() for p in old_roots)
absent_old_roots = [p for p in old_roots if not Path(p).is_dir()]
with zipfile.ZipFile(archive) as bundle:
    assert bundle.testzip() is None
    for name in bundle.namelist():
        assert not Path(name).is_absolute() and ".." not in Path(name).parts
    bundle.extractall(restored)
manifest = json.loads((restored / "source-object-manifest.json").read_text())
for item in manifest["modules"]:
    command = item["compile_record"]["command"]
    output_path = command[command.index("-o") + 1]
    object_relative = item["objects"][0]["file"]
    assert output_path.endswith(object_relative)
    original_new_lib = str(Path(output_path[:-len(object_relative)]) / "lib")
    assert original_new_lib not in old_roots
for rel, expected in manifest["payload"].items():
    raw = (restored / rel).read_bytes()
    assert len(raw) == expected["size"]
    assert hashlib.sha256(raw).hexdigest() == expected["sha256"], rel

# Resolve the ImbalancedChen namespace from the extracted overlay first.
# Only unchanged old imports are linked, in the original LEAN_PATH order.
# The four selected new objects must remain real extracted files.
aliases = 0
for root in old_roots:
    namespace = Path(root) / "ImbalancedChen"
    if not namespace.is_dir():
        continue
    for source in sorted(namespace.rglob("*")):
        if not source.is_file():
            continue
        target = restored / "lib" / "ImbalancedChen" / source.relative_to(namespace)
        if not target.exists():
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to(source.resolve())
            aliases += 1
for item in manifest["modules"]:
    for obj in item["objects"]:
        path = restored / obj["file"]
        assert path.is_file() and not path.is_symlink()
        assert hashlib.sha256(path.read_bytes()).hexdigest() == obj["sha256"]

env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(restored / "lib")] + old_roots))
command = ["/usr/bin/time", "-f", "elapsed=%e rss_kb=%M exit=%x", lean,
           "-DElab.async=false", "-DwarningAsError=true", "RestoreCheck.lean"]
log = restored / "restore-import.log"
begin = time.monotonic()
with log.open("w") as output:
    run = subprocess.run(command, cwd=restored / "src", env=env,
                         stdout=output, stderr=subprocess.STDOUT)
report = {
    "archive_sha256": hashlib.sha256(archive.read_bytes()).hexdigest(),
    "restored_path": str(restored), "zip_integrity": "PASS",
    "all_payload_hashes": "PASS", "new_real_objects": 4,
    "unchanged_import_aliases": aliases, "old_path_file": str(old_path_file),
    "absent_old_path_components_preserved": absent_old_roots,
    "command": command, "exit_code": run.returncode,
    "elapsed_seconds": time.monotonic() - begin,
    "original_new_object_directory_in_lean_path": False,
    "log": str(log),
}
(restored / "restore-record.json").write_text(json.dumps(report, indent=2) + "\n")
print(log.read_text(), flush=True)
print(json.dumps(report), flush=True)
raise SystemExit(run.returncode)
