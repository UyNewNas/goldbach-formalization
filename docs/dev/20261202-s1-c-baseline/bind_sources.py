#!/usr/bin/env python3
"""Bind the actual declaration DAG to source bytes and retained object hashes.

Run in the isolated P1 directory after F089S1BaselineAudit.lean. This does
not claim a fresh rebuild of every imported Mathlib/project module.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def bind(workdir):
    cfg = json.loads((workdir / "expected-project-sources.json").read_text())
    archived = json.loads((workdir / "f073-reuse-bindings.json").read_text())
    dag = json.loads((workdir / "s1-declaration-dag.json").read_text())
    rows = []
    for module in sorted(m for m in dag["modules"] if m.startswith("ImbalancedChen.")):
        relative = Path(*module.split("."))
        object_path = (workdir / "lib" / relative.with_suffix(".olean")).resolve()
        row = {"module": module, "object_path": str(object_path)}
        if not object_path.is_file():
            row["error"] = "MISSING_OBJECT"
            rows.append(row)
            continue
        object_bytes = object_path.read_bytes()
        row.update(object_sha256=sha256(object_bytes), object_bytes=len(object_bytes))
        object_text = str(object_path)
        if "/.lake/build/lib/lean/" in object_text:
            root = Path(object_text.split("/.lake/build/lib/lean/", 1)[0])
            candidates = [root / relative.with_suffix(".lean")]
        elif "/lib/" in object_text:
            root = Path(object_text.split("/lib/", 1)[0])
            candidates = [root / "src" / relative.with_suffix(".lean"),
                          root / relative.with_suffix(".lean")]
        else:
            candidates = [object_path.with_suffix(".lean")]
        source_path = next((p for p in candidates if p.is_file()), None)
        if source_path is None:
            row["error"] = "MISSING_COLOCATED_SOURCE"
            row["source_candidates"] = [str(p) for p in candidates]
            rows.append(row)
            continue
        source = source_path.read_bytes()
        row.update(source_path=str(source_path), source_sha256=sha256(source),
                   source_bytes=len(source), source_git_blob=git_blob(source))
        if module in archived["modules"]:
            certificate = archived["modules"][module]
            row.update(binding="existing_F073_checkpoint",
                       expected_source_sha256=certificate["source_sha256"],
                       expected_object_sha256=certificate["olean_sha256"],
                       receipt_fingerprint=certificate["receipt_fingerprint"],
                       receipt_file_sha256=certificate["receipt_file_sha256"])
            row["matched"] = (row["source_sha256"] == certificate["source_sha256"]
                              and row["object_sha256"] == certificate["olean_sha256"])
        else:
            expected = cfg["expected_git_blobs"].get(module)
            row.update(binding="Git_source_and_recorded_object", expected_git_blob=expected)
            row["matched"] = expected is not None and row["source_git_blob"] == expected
        rows.append(row)
    pins = dict(cfg["pins"])
    pins["runtime_lean"] = subprocess.run(["lean", "--version"], check=True,
                                         capture_output=True, text=True).stdout.strip()
    package_roots = {}
    for entry in os.environ.get("LEAN_PATH", "").split(":"):
        if "/.lake/build/lib/lean" not in entry:
            continue
        package = Path(entry.split("/.lake/build/lib/lean", 1)[0]).resolve()
        if package.name not in ("mathlib", "goldbach"):
            continue
        result = subprocess.run(["git", "-C", str(package), "rev-parse", "HEAD"],
                                capture_output=True, text=True)
        if result.returncode == 0:
            package_roots[package.name] = {"path": str(package), "revision": result.stdout.strip()}
    result = {
        "parent_commit": cfg["parent_commit"],
        "pins": pins,
        "runtime_package_revisions": package_roots,
        "scope": "actual type/proof declaration DAG; source byte binding plus object hashes; retained imports are not all freshly rebuilt",
        "roots": dag["roots"],
        "declaration_count": len(dag["project_declarations"]),
        "project_module_count": len(rows),
        "all_dag_module_count": len(dag["modules"]),
        "matched": sum(bool(r.get("matched")) for r in rows),
        "checkpoint_matched": sum(bool(r.get("matched")) and r.get("binding") == "existing_F073_checkpoint" for r in rows),
        "modules": rows,
    }
    (workdir / "s1-source-bindings.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    mismatches = [r for r in rows if not r.get("matched")]
    print(json.dumps({k: v for k, v in result.items() if k not in ("modules", "roots")}, ensure_ascii=False))
    print(json.dumps({"mismatches": mismatches}, ensure_ascii=False))
    if mismatches:
        raise SystemExit(1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--workdir", type=Path, default=Path.cwd())
    bind(parser.parse_args().workdir.resolve())
