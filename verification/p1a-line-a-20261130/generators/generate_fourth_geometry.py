#!/usr/bin/env python3
"""Generate candidate Lean geometry certificates from the original fourth archive."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys
from types import SimpleNamespace

import numpy as np


ARCHIVE_SHA = "561f5dc9ff2f6d64ba739de830511f6f68bf1f7be0c724655a8435c7edb914da"
ARCHIVE_ROWS = 3_699_127
SEGMENTS = 247
ROW_BYTES = 17
BLOCK_ROWS = 750
BANK_SIZE = 192
MATHLIB = "e4c91783ca8e6a7c693ae624ade32fd22d4e43c1"
ROOT = Path(__file__).resolve().parents[3]
GEN_DIR = Path(__file__).resolve().parent
DTYPE = np.dtype([("lo", "<u2", (4,)), ("hi", "<u2", (4,)), ("mask", "u1")])
WEIGHTS = np.array([1, 2, 3, 1], dtype=np.int64)
SUM = (0, np.full(4, 32, dtype=np.int64))
CUBE = (0, np.array([32, 32, 96, 0], dtype=np.int64))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_archive(repo):
    directory = repo / "proof-continuation-data" / "fourth-original"
    archive = directory / "FourthRows17LE.bin"
    metadata = json.loads((directory / "source-manifest.json").read_text(encoding="utf-8"))
    if (metadata.get("schema") != "ORIGINAL_FOURTH_RAW_DATA_PACKAGE_V1"
            or metadata.get("record_count") != ARCHIVE_ROWS
            or metadata.get("segment_count") != SEGMENTS
            or len(metadata.get("segments", [])) != SEGMENTS
            or metadata["wire"]["bytes_per_record"] != ROW_BYTES
            or metadata["wire"]["sha256"] != ARCHIVE_SHA
            or metadata["wire"]["size_bytes"] != ROW_BYTES * ARCHIVE_ROWS
            or archive.stat().st_size != ROW_BYTES * ARCHIVE_ROWS
            or file_digest(archive) != ARCHIVE_SHA):
        raise ValueError("Original fourth archive or wire metadata does not match the locked input")
    wire = np.memmap(archive, dtype=DTYPE, mode="r")
    cursor = 0
    for i, segment in enumerate(metadata["segments"]):
        count = segment["row_count"]
        if (segment["segment"] != i or segment["row_start"] != cursor or count <= 0
                or segment["byte_offset"] != ROW_BYTES * cursor
                or segment["byte_length"] != ROW_BYTES * count
                or digest(wire[cursor:cursor + count].tobytes()) != segment["wire_sha256"]):
            raise ValueError(f"Invalid original segment {i}")
        cursor += count
    if cursor != ARCHIVE_ROWS:
        raise ValueError("Original manifest does not cover all wire occurrences")
    return wire, metadata["segments"]


def tent(mask):
    selected = np.array([(mask >> j) & 1 for j in range(4)], dtype=np.int64)
    return ((3_276_800, 16 * selected), (5_836_800, -48 * selected))


OLD = [tent(mask) for mask in (1, 3, 7, 5, 6)]
OLD.append(((3_916_800, np.array([0, 0, -12, 0], dtype=np.int64)),))


def subtract(left, right):
    return left[0] - right[0], left[1] - right[1]


def corner(affine, lo, hi, upper=False):
    constant, coefficients = affine
    endpoints = np.where((coefficients >= 0) != upper, lo, hi)
    return constant + (endpoints * coefficients).sum(axis=1)


def geometry_witnesses(lo, hi, mask):
    """Candidate old residual witness per hull, or -1 when a guard fails."""
    new = tent(mask)
    lower = lambda affine: corner(affine, lo, hi)
    upper = lambda affine: corner(affine, lo, hi, upper=True)
    cube = np.maximum.reduce([
        np.minimum.reduce([lower(subtract(a, CUBE)) for a in old]) for old in OLD
    ])
    gap = np.minimum.reduce([
        np.minimum.reduce([
            np.maximum.reduce([lower(subtract(a, b)) for b in old]) for a in new
        ]) for old in OLD
    ])
    selected = np.array([(mask >> j) & 1 for j in range(4)], dtype=np.int64)
    gates = [(3_276_800, np.zeros(4, dtype=np.int64))]
    full = np.array([[int(i < j) + 2 * int(i == j) for i in range(4)] for j in range(4)])
    gates.extend((0, 32 * row) for row in full)
    earlier_unselected = np.zeros(4, dtype=np.int64)
    for j in range(4):
        if not selected[j]:
            coeff = selected + earlier_unselected
            coeff[j] += 2
            gates.append((0, 32 * coeff))
            earlier_unselected[j] = 1
    gate = np.minimum.reduce([lower(subtract(a, b)) for a in new for b in gates])
    residual_lower = np.stack([
        np.minimum.reduce([lower(subtract(a, SUM)) for a in old]) for old in OLD
    ])
    old_upper = np.maximum.reduce([
        np.minimum.reduce([upper(subtract(a, SUM)) for a in old]) for old in OLD
    ])
    residual_upper = np.maximum(
        old_upper, np.minimum.reduce([upper(subtract(a, SUM)) for a in new])
    )
    valid = ((9 <= mask <= 15) & (lo[:, 3] >= 3072) & (hi[:, 0] <= 39936)
             & np.all(lo < hi, axis=1)
             & np.all(hi[:, 1:] <= lo[:, :-1], axis=1)
             & (cube > 0) & (gap > 0) & (gate > 0)
             & (residual_upper < 160 * lo[:, 3])
             & np.any(residual_lower > 0, axis=0))
    return np.where(valid, np.argmax(residual_lower > 0, axis=0), -1)


def accepted_hulls(wire):
    """Group by mask/root cube, then bisect only hulls that fail."""
    lows = wire["lo"].astype(np.int64)
    highs = wire["hi"].astype(np.int64)
    masks = wire["mask"]
    keys = masks.astype(np.int64)
    for column in (lows // 1024).T:
        keys = (keys << 6) | column
    order = np.argsort(keys, kind="stable")
    keys = keys[order]
    sizes = np.diff(np.r_[0, np.flatnonzero(keys[1:] != keys[:-1]) + 1, len(order)])
    accepted = []
    while len(order):
        starts = np.r_[0, np.cumsum(sizes[:-1])]
        lower = np.minimum.reduceat(lows[order], starts, axis=0)
        upper = np.maximum.reduceat(highs[order], starts, axis=0)
        tags = masks[order[starts]]
        witnesses = np.full(len(sizes), -1)
        for tag in np.unique(tags):
            take = tags == tag
            witnesses[take] = geometry_witnesses(lower[take], upper[take], int(tag))
        for j in np.flatnonzero(witnesses >= 0):
            where = order[starts[j]:starts[j] + sizes[j]].copy()
            accepted.append((where, lower[j].tolist(), upper[j].tolist(), int(tags[j]),
                             int(witnesses[j])))
        failed = witnesses < 0
        if not failed.any():
            break
        order = order[np.repeat(failed, sizes)]
        sizes = sizes[failed]
        starts = np.r_[0, np.cumsum(sizes[:-1])]
        min_lo = np.minimum.reduceat(lows[order], starts, axis=0)
        max_lo = np.maximum.reduceat(lows[order], starts, axis=0)
        span = (max_lo - min_lo) * WEIGHTS
        axes = span.argmax(axis=1)
        index = np.arange(len(axes))
        if np.any(span[index, axes] <= 0):
            bad = index[span[index, axes] <= 0][0]
            raise ValueError(f"No valid hull for the record at segment offset {order[starts[bad]]}")
        cut = (min_lo[index, axes] + max_lo[index, axes]) // 2
        member = np.repeat(np.arange(len(axes)), sizes)
        side = lows[order, axes[member]] > cut[member]
        split = (member << 1) | side
        move = np.argsort(split, kind="stable")
        order, split = order[move], split[move]
        sizes = np.diff(np.r_[0, np.flatnonzero(split[1:] != split[:-1]) + 1, len(order)])
    accepted.sort(key=lambda hull: int(hull[0].min()))
    if len(accepted) > 65536:
        raise ValueError("Segment hull IDs exceed the verified 16-bit format")
    owners = np.full(len(wire), -1)
    hulls = []
    for i, (positions, lo, hi, mask, old) in enumerate(accepted):
        if np.any(owners[positions] >= 0):
            raise ValueError("Duplicate owner position in generated metadata")
        owners[positions] = i
        hulls.append((lo, hi, mask, old))
    if np.any(owners < 0):
        raise ValueError("Generated metadata leaves uncovered original occurrences")
    return hulls, owners.astype("<u2")


def vector(values):
    return "![" + ", ".join(map(str, values)) + "]"


def owner_blocks(values):
    raw = values.tobytes()
    pieces = [raw[i:i + 128] for i in range(0, len(raw), 128)]
    return ",\n    ".join(f"({len(piece)}, {hex(int.from_bytes(piece, 'little'))})" for piece in pieces)


def module_text(namespace, imports, body, audits):
    return ("\n".join(f"import {name}" for name in imports)
            + f"\n\nnamespace {namespace}\n\n"
            + body + f"\n\nend {namespace}\n\n"
            + "\n".join(f"#print axioms {namespace}.{name}" for name in audits) + "\n")


def emit(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError(f"{path} already has different content")
        return
    temporary = path.with_suffix(path.suffix + ".pending")
    temporary.write_bytes(data)
    temporary.replace(path)


def generate(args, wire, segments):
    segment = segments[args.segment]
    start, count = segment["row_start"], segment["row_count"]
    source = wire[start:start + count]
    hulls, ids = accepted_hulls(source)
    available = (count + BLOCK_ROWS - 1) // BLOCK_ROWS
    stop = available if args.blocks is None else args.first_block + args.blocks
    if not 0 <= args.first_block < stop <= available:
        raise ValueError(f"Segment {args.segment} has {available} proof blocks")
    prefix = f"P1OriginalFourthGeometryS{args.segment:03}"
    namespace = f"ImbalancedChen.{prefix}"
    modules = []

    def add(suffix, imports, body, audits, rows=None):
        module = f"ImbalancedChen.{prefix}{suffix}"
        raw = module_text(namespace, imports, body, audits).encode()
        record = {"module": module, "source_sha256": digest(raw), "imports": imports}
        if rows is not None:
            record["archive_range"] = rows
        modules.append(record)
        emit(args.out / Path(*module.split(".")).with_suffix(".lean"), raw)

    def add_bank(index):
        data = hulls[index * BANK_SIZE:(index + 1) * BANK_SIZE]
        lines = ",\n".join(
            f"    checkedHullFromEndpoints {vector(lo)} {vector(hi)} {mask} {old} (by decide)\n"
            "      (by unfold PositiveOldResidualOn; decide)" for lo, hi, mask, old in data
        )
        previous = f"partsThrough{index - 1:03} ++ " if index else ""
        imports = [f"ImbalancedChen.{prefix}Bank{index - 1:03}" if index
                   else "ImbalancedChen.P1OriginalFourthPartitionedHullAdmission"]
        add(f"Bank{index:03}", imports, f"""open P1OriginalFourthOwnerWords16 (checkedHullFromEndpoints)
open P1OriginalFourthPartitionedHullAdmission (HullPartition)
open P1OriginalFourthHullBinding (CheckedHull)
open P1OriginalFourthHullGeometry (PositiveOldResidualOn)

set_option maxHeartbeats 24000000 in
private noncomputable def bank : Array CheckedHull := #[
{lines}]

set_option maxRecDepth 100000 in
noncomputable def partsThrough{index:03} : List HullPartition :=
  {previous}[⟨{len(data)}, bank, by decide⟩]""", [f"partsThrough{index:03}"])

    next_bank = 0
    block_imports, block_names = [], []
    for i in range(args.first_block, stop):
        relative = i * BLOCK_ROWS
        block_ids = ids[relative:relative + BLOCK_ROWS]
        begin, size = start + relative, len(block_ids)
        bank = int(block_ids.max()) // BANK_SIZE
        while next_bank <= bank:
            add_bank(next_bank)
            next_bank += 1
        name = f"admittedBlock{i:02}"
        add(f"Block{i:02}", [f"ImbalancedChen.{prefix}Bank{bank:03}"], f"""open P1OriginalFourthDenseHullAdmission
open P1OriginalFourthPartitionedHullAdmission
open P1OriginalFourthArchiveWireSource (originalFourth_wire_source)

private def ownerWords : List (ℕ × ℕ) :=
  [{owner_blocks(block_ids)}]

set_option maxRecDepth 180000 in
set_option maxHeartbeats 12000000 in
private theorem checked :
    checkIndexedPartitioned16 partsThrough{bank:03} {begin} {size} ownerWords = true := by
  decide

theorem {name} : AdmitsArchiveRange {begin} {size} :=
  admitsIndexedPartitioned16 partsThrough{bank:03} {begin} {size} ownerWords
    (by rw [originalFourth_wire_source.2.1]; decide) checked""", [name], [begin, size])
        block_imports.append(f"ImbalancedChen.{prefix}Block{i:02}")
        block_names.append(name)

    begin = start + args.first_block * BLOCK_ROWS
    size = min(stop * BLOCK_ROWS, count) - args.first_block * BLOCK_ROWS
    joined = block_names[-1]
    for name in reversed(block_names[:-1]):
        joined = f"admitsArchiveRange_append {name} ({joined})"
    suffix = f"Window{args.first_block:02}_{stop:02}"
    final_name = "admittedSegment" if begin == start and size == count else "admitted" + suffix
    add(suffix, block_imports, f"""open P1OriginalFourthDenseHullAdmission

theorem {final_name} : AdmitsArchiveRange {begin} {size} :=
  {joined}""", [final_name])
    plan = {"archive_sha256": ARCHIVE_SHA, "segment": args.segment,
            "segment_wire_sha256": segment["wire_sha256"], "segment_rows": count,
            "covered_start": begin, "candidate_rows": size, "verified_rows": 0,
            "hulls_in_segment": len(hulls), "banks_in_plan": next_bank,
            "terminal_declaration": f"{namespace}.{final_name}", "modules": modules}
    filename = args.out / f"seg{args.segment:03}-b{args.first_block:02}-b{stop:02}.json"
    emit(filename, (json.dumps(plan, indent=2) + "\n").encode())
    print(json.dumps({"plan": str(filename), "candidate_rows": size, "verified_rows": 0}))


def read_plan(path):
    plan = json.loads(path.read_text(encoding="utf-8"))
    if (plan.get("archive_sha256") != ARCHIVE_SHA or not plan.get("modules")
            or plan.get("verified_rows") != 0):
        raise ValueError("Invalid geometry plan")
    start = plan["covered_start"]
    cursor = start
    count = plan["candidate_rows"]
    for module in plan["modules"]:
        name = module["module"]
        if not re.fullmatch(r"ImbalancedChen\.P1OriginalFourthGeometryS[0-9]{3}\w+", name):
            raise ValueError(f"Invalid generated module name: {name}")
        source = path.parent / Path(*name.split(".")).with_suffix(".lean")
        raw = source.read_bytes()
        if digest(raw) != module["source_sha256"]:
            raise ValueError(f"Source changed since generation: {source}")
        text = raw.decode()
        if re.findall(r"^import (\S+)$", text, re.M) != module["imports"]:
            raise ValueError(f"Planned imports differ from the source: {source}")
        if "archive_range" in module:
            m = re.search(r"^theorem admittedBlock\d+ : AdmitsArchiveRange (\d+) (\d+) :=$", text, re.M)
            if m is None or list(map(int, m.groups())) != module["archive_range"]:
                raise ValueError(f"Planned range differs from the source theorem: {source}")
            offset, size = module["archive_range"]
            if offset != cursor or size <= 0:
                raise ValueError("Planned block ranges contain a gap or overlap")
            cursor += size
    if cursor != start + count or count <= 0:
        raise ValueError("Block ranges do not cover the requested window")
    name = plan["modules"][-1]["module"]
    terminal_source = (path.parent / Path(*name.split(".")).with_suffix(".lean")).read_text(encoding="utf-8")
    space, declaration = plan["terminal_declaration"].rsplit(".", 1)
    if (f"namespace {space}\n" not in terminal_source
            or f"theorem {declaration} : AdmitsArchiveRange {start} {count} :=\n" not in terminal_source):
        raise ValueError("Terminal declaration differs from the covered range")
    return plan


def verify(args):
    # Reuse the production receipt runner and its source, import, object,
    # compiler and independent replay hash checks.
    sys.path.insert(0, str(args.runner_dir.resolve()))
    from g19_verify import Runner
    if args.max_new_modules is not None and args.max_new_modules < 1:
        raise ValueError("--max-new-modules must be positive")
    plan = read_plan(args.plan)
    runner = Runner(SimpleNamespace(root=args.plan.parent, lib=args.lib,
        lean_path_file=args.lean_path_file, mathlib=MATHLIB, phase_timeout=args.phase_timeout,
        worker_memory_mib=args.worker_memory_mib, min_free_mib=args.min_free_mib, workers=1))
    fresh, checked, terminal = 0, [], False
    for module in plan["modules"]:
        if args.max_new_modules is not None and fresh >= args.max_new_modules:
            break
        name = module["module"].removeprefix("ImbalancedChen.")
        source = runner.root / "ImbalancedChen" / (name + ".lean")
        if file_digest(source) != module["source_sha256"]:
            raise ValueError(f"Source changed since generation: {source}")
        receipt = runner.run(name, role="original-fourth-geometry")
        if receipt.get("status") != "PASS":
            print(json.dumps({"status": "FAILED", "failed_module": name, "failure": receipt["status"],
                              "receipt": str(runner.logs / name / "receipt.json"), "checked_ranges": checked}))
            return 1
        if not receipt.get("resumed"):
            fresh += 1
        if "archive_range" in module:
            checked.append(module["archive_range"])
        terminal = module is plan["modules"][-1]
    print(json.dumps({"status": "PASS" if terminal else "PARTIAL", "fresh_modules": fresh,
                      "checked_ranges": checked, "verified_rows": sum(size for _, size in checked),
                      "terminal_declaration": plan["terminal_declaration"] if terminal else None}))
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    generator = commands.add_parser("generate")
    generator.add_argument("--repo", type=Path, default=ROOT)
    generator.add_argument("--out", type=Path, required=True)
    generator.add_argument("--segment", type=int, choices=range(SEGMENTS), required=True)
    generator.add_argument("--first-block", type=int, default=0)
    generator.add_argument("--blocks", type=int)
    all_segments = commands.add_parser("plan-all")
    all_segments.add_argument("--repo", type=Path, default=ROOT)
    verifier = commands.add_parser("verify")
    verifier.add_argument("--plan", type=Path, required=True)
    verifier.add_argument("--lib", type=Path, required=True)
    verifier.add_argument("--lean-path-file", type=Path, required=True)
    verifier.add_argument("--runner-dir", type=Path, default=GEN_DIR.parent / "g19-automation")
    verifier.add_argument("--max-new-modules", type=int)
    verifier.add_argument("--phase-timeout", type=int, default=150)
    verifier.add_argument("--worker-memory-mib", type=int, default=12500)
    verifier.add_argument("--min-free-mib", type=int, default=4)
    args = parser.parse_args()
    try:
        if args.command == "verify":
            return verify(args)
        wire, segments = read_archive(args.repo)
        if args.command == "generate":
            generate(args, wire, segments)
        else:
            total = 0
            for segment in segments:
                start, count = segment["row_start"], segment["row_count"]
                hulls, _ = accepted_hulls(wire[start:start + count])
                total += len(hulls)
            print(json.dumps({"segments": len(segments), "candidate_rows": len(wire),
                              "candidate_hulls": total, "verified_rows": 0}))
    except (ValueError, OSError) as exc:
        parser.exit(1, f"{exc}\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
