#!/usr/bin/env python3
"""Read-only, hash-bound inventory of legacy Lean cache object manifests.

Matching bytes are recovery candidates, not a Lean import or kernel verdict.
Search roots are ordered exactly as a LEAN_PATH overlay would be ordered.
"""
from __future__ import annotations

import argparse
import csv
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import stat
import sys
import tempfile


MAX_MANIFEST_BYTES = 64 * 1024 * 1024


class ManifestError(ValueError):
    """Malformed inventory input, distinct from missing cached bytes."""


def module_path(name: object) -> Path:
    if not isinstance(name, str) or not name or name.strip() != name:
        raise ManifestError("module must be a nonempty dotted name")
    if any(c in name for c in "/\\:\x00\r\n") or any(not p for p in name.split(".")):
        raise ManifestError(f"unsafe module name: {name!r}")
    return Path(*name.split(".")).with_suffix(".olean")


def read_manifest(path: Path, root_declaration: str | None = None) -> tuple[list[dict], str]:
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rb") as stream:
        data = stream.read(MAX_MANIFEST_BYTES + 1)
    if len(data) > MAX_MANIFEST_BYTES:
        raise ManifestError("manifest exceeds the 64 MiB uncompressed limit")
    text = data.decode("utf-8-sig")
    roots = None
    if path.suffix == ".tsv":
        reader = csv.DictReader(io.StringIO(text), delimiter="\t")
        if not reader.fieldnames or not {"module", "olean_sha256", "bytes"} <= set(reader.fieldnames):
            raise ManifestError("TSV requires module, olean_sha256 and bytes columns")
        rows = list(reader)
    else:
        document = json.loads(text)
        if not isinstance(document, dict) or "module_objects" not in document:
            raise ManifestError("JSON requires a module_objects collection")
        rows = document["module_objects"]
        roots = document.get("root_dependency_summaries")
        if isinstance(rows, dict):
            normalized = []
            for module, row in rows.items():
                if not isinstance(row, dict) or row.get("module", module) != module:
                    raise ManifestError("module_objects mapping key and module differ")
                normalized.append({**row, "module": module})
            rows = normalized
        if not isinstance(rows, list):
            raise ManifestError("module_objects must be an array or module-keyed mapping")
    if not rows:
        raise ManifestError("manifest has no expected objects")
    objects = {}
    for row in rows:
        if not isinstance(row, dict):
            raise ManifestError("each module object must be a record")
        module = row.get("module")
        module_path(module)
        if module in objects:
            raise ManifestError(f"duplicate module: {module}")
        digest = row.get("olean_sha256")
        if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-fA-F]{64}", digest):
            raise ManifestError(f"invalid olean_sha256 for {module}")
        size = row.get("olean_bytes", row.get("bytes"))
        if isinstance(size, str) and size.isdecimal():
            size = int(size)
        if type(size) is not int or size < 0:
            raise ManifestError(f"invalid expected byte count for {module}")
        objects[module] = {
            "module": module, "sha256": digest.lower(), "bytes": size,
            "source_status": row.get("source_status"),
            "provenance": {key: row[key] for key in (
                "olean_path", "resolved_olean", "resolved_object", "lean_path_index",
                "inferred_adjacent_source", "adjacent_source_exists", "source_sha256",
                "source_git_blob_sha", "source_git_blob", "source_bytes"
            ) if key in row},
        }
    scope = "all_expected_objects"
    if root_declaration is not None:
        if not isinstance(roots, list):
            raise ManifestError("declaration selection requires root_dependency_summaries")
        selected = [r for r in roots if isinstance(r, dict) and r.get("root") == root_declaration]
        if len(selected) != 1:
            raise ManifestError("root declaration must identify exactly one recorded summary")
        modules = selected[0].get("modules")
        if not isinstance(modules, list) or not modules:
            raise ManifestError("selected declaration has no module list")
        for module in modules:
            module_path(module)
            if module not in objects:
                raise ManifestError(f"selected declaration references unlisted module: {module}")
        if len(set(modules)) != len(modules):
            raise ManifestError("selected declaration has duplicate modules")
        objects = {module: objects[module] for module in modules}
        scope = "declaration_dependency_subset_not_import_closure"
    return list(objects.values()), scope


def inspect_candidate(root: Path, index: int, expected: dict) -> dict:
    path = root / module_path(expected["module"])
    top = expected["module"].split(".")[0]
    package_root_present = (root / top).is_dir() or (root / (top + ".olean")).is_file()
    result = {"root_index": index, "root": str(root), "path": str(path),
              "real_path": None, "resolves": False, "matches": False,
              "package_root_present": package_root_present}
    try:
        before = path.stat()
        if not stat.S_ISREG(before.st_mode):
            return {**result, "status": "not_regular_file"}
        result.update(resolves=True, real_path=str(path.resolve(strict=True)), bytes=before.st_size)
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            while block := stream.read(1024 * 1024):
                digest.update(block)
            after = os.fstat(stream.fileno())
        current = path.stat()
        signature = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
        if signature(before) != signature(after) or signature(after) != signature(current):
            return {**result, "status": "changed_during_read"}
        result["sha256"] = digest.hexdigest()
        result["matches"] = (before.st_size == expected["bytes"] and
                             result["sha256"] == expected["sha256"])
        result["status"] = "matching_bytes" if result["matches"] else "byte_mismatch"
    except FileNotFoundError:
        result["status"] = "broken_symlink" if path.is_symlink() else "absent"
    except (OSError, RuntimeError) as exc:
        result.update(status="read_error", error=str(exc))
    return result


def inventory(manifest: Path, search_roots: list[Path], root_declaration: str | None = None) -> dict:
    expected, scope = read_manifest(manifest, root_declaration)
    roots = [path.expanduser().absolute() for path in search_roots]
    if not roots:
        raise ManifestError("at least one search root is required")
    items = []
    for obj in expected:
        candidates = [inspect_candidate(root, i, obj) for i, root in enumerate(roots)]
        # Lean 4.33 resolves the top-level package root first, even when the
        # selected root lacks this particular submodule's .olean file.
        first = next((c for c in candidates if c["package_root_present"]), None)
        matches = [c for c in candidates if c["matches"]]
        status = "matched" if first and first["matches"] else "shadowed" if matches else "missing"
        items.append({"module": obj["module"], "status": status, "expected": obj,
                      "source_status": obj["source_status"], "first_resolution": first,
                      "recoverable_matches": matches, "candidates": candidates})
    counts = {status: sum(item["status"] == status for item in items)
              for status in ("matched", "missing", "shadowed")}
    return {
        "schema": "lean-cache-inventory-v1", "scope": scope,
        "manifest": str(manifest.absolute()), "root_declaration": root_declaration,
        "search_roots": [str(root) for root in roots], "expected_count": len(items),
        "expected_bytes": sum(item["expected"]["bytes"] for item in items),
        **{f"{key}_count": value for key, value in counts.items()},
        "missing_bytes": sum(item["expected"]["bytes"] for item in items if item["status"] == "missing"),
        "shadowed_bytes": sum(item["expected"]["bytes"] for item in items if item["status"] == "shadowed"),
        "recoverable_count": counts["matched"] + counts["shadowed"],
        "byte_inventory_complete": not (counts["missing"] or counts["shadowed"]),
        "lean_import_check": "NOT_RUN", "kernel_replay": "NOT_RUN",
        "resolution_model": "simulated_first_top_level_directory_or_olean_root; actual_Lean_import_not_run",
        "count_semantics": "matched is first-resolution exact bytes; shadowed has a later exact copy; missing has no exact copy",
        "items": items,
    }


def write_report(path: Path, payload: str, manifest: Path, report: dict) -> None:
    resolved = path.resolve()
    object_paths = {Path(candidate[key]).resolve()
                    for item in report["items"] for candidate in item["candidates"]
                    for key in ("path", "real_path") if candidate.get(key)}
    if path.is_symlink() or resolved == manifest.resolve() or resolved in object_paths:
        raise ManifestError("report output must not replace the manifest or any cache object")
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=path.parent,
                                         prefix=".lean-inventory-", delete=False) as stream:
            temporary = Path(stream.name)
            stream.write(payload)
        os.replace(temporary, path)
    finally:
        if temporary is not None and temporary.exists():
            temporary.unlink()


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--search-root", type=Path, action="append", required=True,
                        help="ordered object root containing Module/Name.olean; repeat to add roots")
    parser.add_argument("--root-declaration", help="select a recorded declaration subset, not import closure")
    parser.add_argument("--output", type=Path, help="optional JSON report file; cache files are never changed")
    args = parser.parse_args(argv)
    try:
        report = inventory(args.manifest, args.search_root, args.root_declaration)
        payload = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
        if args.output:
            write_report(args.output, payload, args.manifest, report)
        sys.stdout.write(payload)
        return 0 if report["byte_inventory_complete"] else 1
    except (ManifestError, OSError, UnicodeError, json.JSONDecodeError, csv.Error, EOFError) as exc:
        print(json.dumps({"error": str(exc), "kind": "inventory_input_or_io_error"}), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
