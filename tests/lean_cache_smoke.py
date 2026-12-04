#!/usr/bin/env python3
"""Exercise backup and isolated restore with real Lean objects and kernel replay.

Requires a real Lean toolchain including leanchecker. The work directory must
not exist. All generated sources, objects, receipts and the bundle are retained.
"""
from __future__ import annotations

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time


PROJECT_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PROJECT_ROOT / "tools"))
import lean_cache as cache  # noqa: E402


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def execute(command, *, cwd, env, log, timeout=300):
    started = time.monotonic()
    result = subprocess.run([str(arg) for arg in command], cwd=cwd, env=env,
                            capture_output=True, text=True, timeout=timeout)
    record = {"command": [str(arg) for arg in command], "cwd": str(cwd),
              "exit_code": result.returncode,
              "seconds": round(time.monotonic() - started, 6),
              "stdout": result.stdout, "stderr": result.stderr}
    with log.open("a", encoding="utf-8") as stream:
        stream.write(json.dumps(record, ensure_ascii=False) + "\n")
    check(result.returncode == 0,
          f"command failed ({result.returncode}): {command[0]}\n{result.stdout}{result.stderr}")
    return record


def write_sources(project):
    sources = {
        "Base": (
            "module\n\npublic section\n\nnamespace Demo\n\n"
            "@[expose] def base (n : Nat) : Nat := n + 7\n\n"
            "theorem base_zero : base 0 = 7 := rfl\n\n"
            + "".join(
                f"theorem base_identity_{i:04d} (n : Nat) : "
                f"base n + {i} = (n + 7) + {i} := rfl\n"
                for i in range(1, 257)
            )
            + "\nend Demo\n"
        ),
        "Middle": (
            "module\n\n"
            "public import Demo.Base\n\n"
            "private theorem middle_aux (n : Nat) : Demo.base n = n + 7 := rfl\n\n"
            "public theorem Demo.middle (n : Nat) : Demo.base n = n + 7 := middle_aux n\n"
        ),
        "Top": (
            "module\n\n"
            "public import Demo.Middle\n\n"
            "public theorem Demo.top (n : Nat) : Demo.base n = n + 7 := Demo.middle n\n"
        ),
    }
    (project / "Demo").mkdir()
    for name, text in sources.items():
        (project / "Demo" / f"{name}.lean").write_text(text, encoding="utf-8")
    return sources


def run_smoke(lean, work, report):
    source, target, bundle = work / "source", work / "target", work / "bundle"
    source.mkdir()
    evidence = source / "evidence"
    evidence.mkdir()
    version_result = subprocess.run([str(lean), "--short-version"], cwd=source,
                                    capture_output=True, text=True, check=True, timeout=30)
    version = version_result.stdout.strip()
    check(version and "\n" not in version, "unexpected Lean short version")
    controls = {
        "lean-toolchain": f"leanprover/lean4:v{version}\n",
        "lakefile.toml": 'name = "leanCacheSmoke"\nversion = "0.1.0"\n\n[[lean_lib]]\nname = "Demo"\n',
        "lake-manifest.json": json.dumps({"version": "1.2.0", "packagesDir": ".lake/packages",
                                           "packages": [], "name": "leanCacheSmoke",
                                           "lakeDir": ".lake", "fixedToolchain": False}, indent=2) + "\n",
    }
    for name, text in controls.items():
        (source / name).write_text(text, encoding="utf-8")
    config = {
        "schema": cache.CONFIG_SCHEMA, "roots": {"project": "."},
        "search_path": ["project:.lake/build/lib/lean"], "source_roots": ["project:."],
        "modules": ["Demo.Top"], "evidence": ["project:evidence"],
    }
    cache.write_json(work / "config.json", config)
    names = write_sources(source)
    object_dir = source / ".lake/build/lib/lean/Demo"
    object_dir.mkdir(parents=True)
    context = cache.Context(config, source, str(lean))
    report.update(lean_version=version, source=str(source), target=str(target), bundle=str(bundle),
                  control_sha256={name: cache.sha256(source / name) for name in controls},
                  compilation=[])
    for name in names:
        src = source / "Demo" / f"{name}.lean"
        obj, ilean = object_dir / f"{name}.olean", object_dir / f"{name}.ilean"
        record = execute([context.lean, "-j1", "-DwarningAsError=true", "-o", obj,
                          "-i", ilean, src], cwd=source, env=context.env,
                         log=evidence / "normal.log")
        record.update(module=f"Demo.{name}", source_sha256=cache.sha256(src),
                      object_sha256=cache.sha256(obj), object_bytes=obj.stat().st_size)
        report["compilation"].append(record)
    sidecars = sorted(p.name for p in object_dir.iterdir() if p.is_file())
    check(any(name.endswith(".olean.private") for name in sidecars),
          "new module syntax did not produce a real .olean.private companion")
    check(any(name.endswith(".olean.server") for name in sidecars),
          "new module syntax did not produce a real .olean.server companion")
    report["compiled_artifacts"] = sidecars
    checker = Path(context.lean).with_name("leanchecker")
    if not checker.is_file():
        checker = context.libdir.parent.parent / "bin" / "leanchecker"
    check(checker.is_file(), f"independent leanchecker missing: {checker}")
    report["source_kernel"] = execute([checker, "--verbose", "Demo.Top"], cwd=source,
                                       env=context.env, log=evidence / "kernel.log")
    receipt = {"schema": "lean-cache-smoke-real-evidence-v1", "lean_version": version,
               "compilation": report["compilation"], "kernel": report["source_kernel"],
               "logs": {name: cache.sha256(evidence / name) for name in ("normal.log", "kernel.log")},
               "scope": "synthetic_three_module_fixture_only"}
    cache.write_json(evidence / "receipt.json", receipt)

    report["backup"] = cache.backup(context, bundle, chunk_bytes=4096)
    check(report["backup"]["chunks"] > 1, "fixture failed to exercise multiple archive chunks")
    manifest = cache.load_bundle(bundle, report["backup"]["manifest_sha256"])
    check({m["module"] for m in manifest["modules"]} == {"Demo.Base", "Demo.Middle", "Demo.Top"},
          "compiled import closure did not include exactly the three fixture modules")
    check(manifest["scope"] == "compiled_module_imports", "unexpected snapshot scope")
    check(any(e["path"].endswith(".olean.private") for e in manifest["entries"]),
          "snapshot omitted .olean.private")
    check(any(e["path"].endswith(".olean.server") for e in manifest["entries"]),
          "snapshot omitted .olean.server")

    target.mkdir()
    for name in controls:
        shutil.copyfile(source / name, target / name)
    check(not (target / "Demo").exists() and not (target / ".lake").exists(),
          "target must begin with controls only")
    destination = cache.Context(config, target, str(lean))
    report["restore"] = cache.restore(destination, bundle)
    check(report["restore"]["installed"] > 0, "fresh target did not install archived files")
    report["verification"] = cache.verify_target(destination, bundle, import_check=True,
                                                  kernel=True, timeout=300)
    verification = report["verification"]
    check(verification["lean_verified"] and verification["kernel_verified"]
          and verification["status"] == "KERNEL_RECHECKED", "target import or kernel check did not pass")
    cache.write_json(work / "target-verification.json", verification)
    report["repeat_restore"] = cache.restore(destination, bundle)
    check(report["repeat_restore"]["installed"] == 0, "repeat restore was not idempotent")
    check(report["repeat_restore"]["reused"] == len(manifest["entries"]),
          "repeat restore did not reuse every manifest entry")

    checked = []
    for entry in manifest["entries"]:
        src, dst = context.destination(entry["path"]), destination.destination(entry["path"])
        source_hash, target_hash = cache.sha256(src), cache.sha256(dst)
        check(source_hash == target_hash == entry["sha256"], f"restored hash mismatch: {entry['path']}")
        check(src.stat().st_size == dst.stat().st_size == entry["size"],
              f"restored size mismatch: {entry['path']}")
        checked.append({"path": entry["path"], "role": entry["role"],
                        "size": entry["size"], "sha256": entry["sha256"]})
    restored_receipt = cache.read_json(target / "evidence/receipt.json")
    check(restored_receipt == receipt, "restored actual compilation receipt differs")
    for record in restored_receipt["compilation"]:
        relative = record["module"].replace(".", "/")
        check(cache.sha256(target / (relative + ".lean")) == record["source_sha256"],
              "source bytes no longer match compilation receipt")
        check(cache.sha256(target / ".lake/build/lib/lean" / (relative + ".olean")) == record["object_sha256"],
              "object bytes no longer match compilation receipt")
    report.update(status="SMOKE_PASSED", verified_entries=checked,
                  verified_roles=dict(Counter(entry["role"] for entry in checked)),
                  archive_manifest_sha256=cache.sha256(bundle / "manifest.json"),
                  source_receipt_sha256=cache.sha256(evidence / "receipt.json"),
                  restored_receipt_sha256=cache.sha256(target / "evidence/receipt.json"))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, required=True, help="absolute path to the Lean executable")
    parser.add_argument("--work-dir", type=Path, required=True, help="absolute new directory; never reused or deleted")
    args = parser.parse_args(argv)
    if not args.lean.is_absolute() or not args.lean.is_file() or not os.access(args.lean, os.X_OK):
        parser.error("--lean must name an absolute executable file")
    if not args.work_dir.is_absolute() or args.work_dir.exists() or args.work_dir.is_symlink():
        parser.error("--work-dir must be an absolute path to a new directory")
    args.work_dir.mkdir(parents=True, exist_ok=False)
    report = {"schema": "lean-cache-real-smoke-v1", "status": "RUNNING",
              "work_dir": str(args.work_dir), "lean": str(args.lean),
              "scope": "real_Lean_synthetic_fixture; no_Full87_or_G19_restore_claim"}
    started = time.monotonic()
    try:
        run_smoke(args.lean, args.work_dir, report)
    except Exception as exc:
        report.update(status="SMOKE_FAILED", error=f"{type(exc).__name__}: {exc}")
    report["seconds"] = round(time.monotonic() - started, 6)
    cache.write_json(args.work_dir / "report.json", report)
    summary = {"status": report["status"], "report": str(args.work_dir / "report.json"),
               "lean_version": report.get("lean_version"), "seconds": report["seconds"],
               "chunks": report.get("backup", {}).get("chunks"),
               "files": len(report.get("verified_entries", [])),
               "lean_verified": report.get("verification", {}).get("lean_verified", False),
               "kernel_verified": report.get("verification", {}).get("kernel_verified", False),
               "repeat_installed": report.get("repeat_restore", {}).get("installed")}
    if "error" in report:
        summary["error"] = report["error"]
    print(json.dumps(summary, ensure_ascii=False, indent=2))
    return 0 if report["status"] == "SMOKE_PASSED" else 1


if __name__ == "__main__":
    raise SystemExit(main())
