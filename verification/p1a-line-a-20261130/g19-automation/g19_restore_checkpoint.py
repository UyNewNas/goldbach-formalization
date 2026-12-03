#!/usr/bin/env python3
"""Verify a relocated production checkpoint and rebind receipt paths."""
import argparse
from functools import cache
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

import g19_verify as verify

CHECKPOINT = "production-full-summary-phase2-checkpoint.json"


@cache
def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def require(condition, detail):
    if not condition:
        raise SystemExit(detail)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--lean-path-file", type=Path,
                        help="base LEAN_PATH of an existing pinned cloud build")
    args = parser.parse_args()
    root = args.root.resolve()
    logs = root / "g19-validation"
    lib = root / "lib"
    summary = json.loads((logs / CHECKPOINT).read_text())
    local = Path(__file__).resolve().parent / "local"
    pin = json.loads((local / "G19_LOCAL_MANIFEST.json").read_text())

    lean = subprocess.check_output(["lean", "--version"], text=True).strip()
    require(lean == summary["toolchain"] and pin["lean_commit"] in lean,
            "Checkpoint Lean version mismatch")
    require(summary["mathlib"] == pin["mathlib"], "Checkpoint Mathlib pin mismatch")
    for name, record in pin["witnesses"].items():
        witness = root / "witnesses" / name
        require(witness.stat().st_size == record["bytes"]
                and digest(witness) == record["sha256"], f"Witness mismatch: {name}")

    if args.lean_path_file:
        base = args.lean_path_file.read_text().strip()
    else:
        revision = subprocess.check_output(
            ["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"], text=True,
        ).strip()
        require(revision == pin["mathlib"], "Lake Mathlib revision mismatch")
        base = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                       text=True).strip()
    import_paths = list(dict.fromkeys([lib] + [
        Path(entry).resolve() for entry in base.split(os.pathsep) if entry
    ]))
    lean_path = os.pathsep.join(map(str, import_paths)) + "\n"
    path_digest = hashlib.sha256(lean_path.encode()).hexdigest()

    replacements = {}
    for name, checkpoint in summary["modules"].items():
        if checkpoint["status"] != "PASS":
            continue
        folder = logs / name
        receipt_path = folder / "receipt.json"
        receipt = json.loads(receipt_path.read_text())
        key = receipt["key"]
        original = checkpoint["key"]
        for field in ("status", "olean_sha256", "normal_log_sha256", "kernel_log_sha256"):
            require(receipt[field] == checkpoint[field], f"Receipt mismatch: {name}/{field}")
        for field in ("source_sha256", "lean", "mathlib", "role"):
            require(key[field] == original[field], f"Receipt key mismatch: {name}/{field}")
        require(key["lean"] == lean and key["mathlib"] == pin["mathlib"],
                f"Toolchain mismatch: {name}")
        for phase in ("normal", "kernel"):
            require(receipt[phase]["exit"] == 0, f"Failed phase: {name}/{phase}")
        require(receipt["audits"] and all(set(v) <= verify.ALLOWED
                                         for v in receipt["audits"].values()),
                f"Axiom audit mismatch: {name}")

        src = root / "ImbalancedChen" / (name + ".lean")
        files = {
            "source_sha256": (src, key),
            "olean_sha256": (lib / "ImbalancedChen" / (name + ".olean"), receipt),
            "normal_log_sha256": (folder / "normal.log", receipt),
            "kernel_log_sha256": (folder / "kernel.log", receipt),
        }
        for field, (path, hashes) in files.items():
            require(digest(path) == hashes[field], f"Checksum mismatch: {path}")
        imports = {}
        for module in re.findall(r"^import\s+(\S+)", src.read_text(), re.M):
            rel = Path(*module.split(".")).with_suffix(".olean")
            found = next((p / rel for p in import_paths if (p / rel).is_file()), None)
            require(found is not None, f"Missing import for {name}: {module}")
            imports[module] = {"path": str(found.resolve()), "sha256": digest(found)}
        expected = {module: item["sha256"] for module, item in original["imports"].items()}
        require({module: item["sha256"] for module, item in imports.items()} == expected,
                f"Imported object mismatch: {name}")
        key["imports"] = imports
        key["lean_path_sha256"] = path_digest
        replacements[receipt_path] = receipt

    require(bool(replacements), "No passing receipts to restore")
    for path, receipt in replacements.items():
        verify.save(path, receipt)
    path_file = root / "lean-path.txt"
    temporary = path_file.with_suffix(".new")
    temporary.write_text(lean_path)
    temporary.replace(path_file)
    print(f"Restored {len(replacements)} PASS receipts, "
          f"{summary['completed_rows_credit']} verified rows; run the production script.")


if __name__ == "__main__":
    main()
