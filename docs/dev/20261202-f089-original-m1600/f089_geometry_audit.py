#!/usr/bin/env python3
"""Read-only geometry audit of the frozen F089 second implementation.

Extract NU and histories from the canonical producer's AST.  Do not import
the producer, construct its sieve table, run quadrature, or read legacy rows.
The resulting geometry checks are not a Lean proof or witness coverage.
"""

from __future__ import annotations

import argparse
import ast
from collections import deque
from fractions import Fraction
import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def extract_histories(source: Path):
    raw = source.read_bytes()
    tree = ast.parse(raw.decode("utf-8"), filename=str(source))
    constants = []
    functions = []
    for node in tree.body:
        if isinstance(node, ast.Assign):
            names = {
                item.id
                for target in node.targets
                for item in ast.walk(target)
                if isinstance(item, ast.Name)
            }
            if "NU" in names:
                constants.append(node)
        if isinstance(node, ast.FunctionDef) and node.name == "histories":
            functions.append(node)
    if len(constants) != 1 or len(functions) != 1:
        raise ValueError("Expected exactly one NU assignment and histories function")

    # Check that the extracted code remains the small rational geometry path.
    selected = ast.Module(body=constants + functions, type_ignores=[])
    allowed_calls = {
        "F", "min", "deque", "enumerate", "len", "set", "sorted", "sum",
        "list", "zip", "str",
    }
    allowed_methods = {"append", "popleft", "extend"}
    for node in ast.walk(selected):
        if isinstance(node, (ast.Import, ast.ImportFrom, ast.With, ast.AsyncWith,
                             ast.Global, ast.Nonlocal)):
            raise ValueError("Unexpected non-geometric statement in extracted AST")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in allowed_calls:
                continue
            if (isinstance(node.func, ast.Attribute)
                    and node.func.attr in allowed_methods):
                continue
            raise ValueError("Unexpected call in extracted geometry AST")

    depths = {
        node.args[2].value
        for node in ast.walk(tree)
        if isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id == "histories"
        and len(node.args) == 3
        and isinstance(node.args[2], ast.Constant)
        and isinstance(node.args[2].value, int)
    }
    if depths != {8}:
        raise ValueError("Frozen producer must call histories with depth 8")
    namespace = {"F": Fraction, "deque": deque}
    exec(compile(selected, str(source) + ":geometry_ast", "exec"), namespace)
    if namespace["NU"] != Fraction(249, 448):
        raise ValueError("Frozen baseline NU changed")
    return namespace["histories"], namespace["NU"], raw


def audit(source: Path, record_path: Path):
    histories, nu, source_bytes = extract_histories(source)
    record_bytes = record_path.read_bytes()
    record = json.loads(record_bytes)
    if record["mesh"] != 1600 or record["limit"] != 0:
        raise ValueError("Expected the frozen complete M1600 limit0 output")
    if [row["cutoff"] for row in record["results"]] != ["19/125", "417/5000"]:
        raise ValueError("Expected exactly the original h and a cutoffs")

    rows = []
    for output_row in record["results"]:
        cutoff = Fraction(output_row["cutoff"])
        cells, geometry = histories(cutoff, record["mesh"], 8)
        checks = {
            "geometry_matches_record": geometry == output_row["geometry"],
            "retained_count_matches_record":
                len(cells) == output_row["retained_outer_boxes"],
            "evaluated_count_matches_retained":
                len(cells) == output_row["evaluated_outer_boxes"],
            "all_outer_lower_at_least_1_1600": all(
                lo >= Fraction(1, 1600)
                for box, _ in cells for lo, hi in box
            ),
            "all_outer_upper_at_most_cutoff": all(
                hi <= cutoff for box, _ in cells for lo, hi in box
            ),
            "all_intervals_nondegenerate": all(
                lo < hi for box, _ in cells for lo, hi in box
            ),
            "all_history_gates_strict": all(
                box[0][1] + 3 * box[1][1] < nu for box, _ in cells
            ),
            "all_diagonal_or_ordered_rectangle": all(
                box[0] == box[1] if diagonal else box[0][0] >= box[1][1]
                for box, diagonal in cells
            ),
        }
        if not all(checks.values()):
            raise AssertionError({"cutoff": str(cutoff), "checks": checks})
        rows.append({
            "cutoff": str(cutoff),
            "retained_cells": len(cells),
            "diagonal_cells": sum(diagonal for _, diagonal in cells),
            "geometry": geometry,
            "checks": checks,
            "minimum_old_core_clip_exact": str(min(
                (nu - box[0][0] - box[1][0]) / 32 for box, _ in cells
            )),
        })
    return {
        "scope": "Frozen second-implementation geometry and output consistency only",
        "source": str(source.resolve()),
        "record": str(record_path.resolve()),
        "source_sha256": hashlib.sha256(source_bytes).hexdigest(),
        "record_sha256": hashlib.sha256(record_bytes).hexdigest(),
        "hash_note": "Hashes are of the exact input bytes; compare them with f089-source-manifest-check.json.",
        "extracted_from_ast": ["NU assignment", "histories"],
        "history_depth_from_producer_call": 8,
        "results": rows,
        "all_geometry_checks_passed": True,
        "quadrature_rerun": False,
        "legacy_witness_rows_read": False,
        "legacy_witness_row_set_equality_verified": False,
        "lean_proof_acceptance": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path,
                        default=ROOT / "f089-source/generator-0781.py")
    parser.add_argument("--record", type=Path,
                        default=ROOT / "f089-source/record-0780.json")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = audit(args.source, args.record)
    text = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if args.output is not None:
        if args.output.resolve() in {args.source.resolve(), args.record.resolve()}:
            raise ValueError("The audit output cannot overwrite an input")
        args.output.write_text(text, encoding="utf-8")
    print(text, end="")


if __name__ == "__main__":
    main()
