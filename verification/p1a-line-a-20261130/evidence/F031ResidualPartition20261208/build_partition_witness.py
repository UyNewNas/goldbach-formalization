#!/usr/bin/env python3
"""Bind the fixed F031 trial2 partition to the existing ClosedCutTree format.

This reconstructs geometry and sums the *existing* candidate charges. It does
not run a sieve table, recalculate a leaf integral, or invoke a Lean compiler.
The generated witness is NOT a Lean-certified partition or integral bound.
"""

from __future__ import annotations

import argparse
import ast
import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile


BASE = "0342e015d83ae2f2afbec67770dc90fa1a4e64d3"
EVIDENCE = "verification/p1a-line-a-20261130/evidence"
ARCHIVE = f"{EVIDENCE}/F031Primitive2DCandidate20261206/F031-primitive-2d-candidate-and-pilot.tar.gz"
ARCHIVE_SHA = "326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989"
TRIAL_SHA = "32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf"
PRODUCER_SHA = "fcc183f961fc056db548ab82a5db9e3747062088f2badd412f100b52b250ab3c"
LEAF_SOURCE = f"{EVIDENCE}/F031Leaf0D10Reuse20261207/P2OriginalCompactPrimitive2DLeaf0D10.lean"
LEAF_SOURCE_SHA = "0ab4d0486e2b52f9ba538ef7af5ad2e73f22ade65e21c1228d89f6d35f42dcad"
DEN = 805306368000
H = DEN // 100
MU = DEN * 25 // 128
RHO = DEN * 19 // 96
CUT = DEN * 1617 // 102400
Q80 = 1 << 80
ACCEPTED_LEAF0 = 16125661723914382
QUOTED_COMPACT = 144590669409566793572719


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_bytes(repo, path):
    return subprocess.check_output(["git", "show", f"{BASE}:{path}"], cwd=repo)


def read_inputs(repo):
    raw = git_bytes(repo, ARCHIVE)
    require(sha(raw) == ARCHIVE_SHA, "Original archive SHA256 mismatch")
    wanted = {"trial2.json", "certify_compact_2d.py", "REPLAY.json"}
    payload = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tf:
        for member in tf.getmembers():
            name = Path(member.name).name
            if name in wanted:
                require(member.isfile() and name not in payload, "Ambiguous archive member")
                payload[name] = tf.extractfile(member).read()
    require(set(payload) == wanted, "Original archive input missing")
    require(sha(payload["trial2.json"]) == TRIAL_SHA, "trial2 SHA256 mismatch")
    require(sha(payload["certify_compact_2d.py"]) == PRODUCER_SHA, "Producer SHA256 mismatch")
    require(sha(git_bytes(repo, LEAF_SOURCE)) == LEAF_SOURCE_SHA, "Accepted leaf0 source mismatch")
    trial = json.loads(payload["trial2.json"])
    replay = json.loads(payload["REPLAY.json"])
    require(trial["source_sha256"] == PRODUCER_SHA, "Wrong producer identity")
    require(replay["candidate_sha256"] == TRIAL_SHA, "Wrong historical replay identity")
    require(int(trial["upper_denominator"]) == Q80, "Wrong charge denominator")
    # Reuse only the inspected, hash-pinned pure children function. Importing the
    # full producer would load unrelated numerical producers and sieve tables.
    parsed = ast.parse(payload["certify_compact_2d.py"])
    functions = [n for n in parsed.body if isinstance(n, ast.FunctionDef) and n.name == "children"]
    require(len(functions) == 1, "Original children function missing or ambiguous")
    namespace = {"__builtins__": {}}
    module = ast.Module(body=functions, type_ignores=[])
    exec(compile(module, "<hash-pinned-original-children>", "exec"), namespace)
    return trial, replay, namespace["children"]


def build_tree(rows, children):
    lookup = {tuple(row[:4]): i for i, row in enumerate(rows)}
    require(len(lookup) == len(rows), "Duplicate source rectangle")
    nodes = []
    seen = set()
    stats = {"source_internal_nodes": 0, "diagonal_ternary_nodes": 0, "source_max_depth": 0}

    def split(axis, cut, left, right):
        nodes.append([axis, cut, left, right])
        return len(nodes) - 1

    def build(cell, depth=0):
        if cell in lookup:
            row = lookup[cell]
            require(row not in seen, "Source leaf visited twice")
            seen.add(row)
            stats["source_max_depth"] = max(stats["source_max_depth"], depth)
            return -row - 1
        stats["source_internal_nodes"] += 1
        require(depth < 64 and stats["source_internal_nodes"] < len(rows), "Incomplete source partition")
        parts = children(cell)
        require(all(c[0] < c[1] and c[2] < c[3] for c in parts), "Degenerate source child")
        refs = [build(c, depth + 1) for c in parts]
        x0, x1, y0, y1 = cell
        if (x0, x1) == (y0, y1):
            require(len(parts) == 3, "Wrong diagonal arity")
            stats["diagonal_ternary_nodes"] += 1
            mid = (x0 + x1) // 2
            return split(0, mid, refs[0], split(1, mid, refs[1], refs[2]))
        require(len(parts) == 2, "Wrong off-diagonal arity")
        if parts[0][1] != x1:
            return split(0, parts[0][1], refs[0], refs[1])
        return split(1, parts[0][3], refs[0], refs[1])

    lower = build((H, MU, H, MU))
    middle = build((MU, RHO, H, MU))
    upper = build((MU, RHO, MU, RHO))
    root = split(0, MU, lower, split(1, MU, middle, upper))
    require(seen == set(range(len(rows))), "Source row omitted")
    return {"root": root, "nodes": nodes}, stats


def ordered_rectangle(bounds):
    """Canonical rectangle under the retained original inequality y <= x.

    Replacing xLo by max(xLo,yLo), and yHi by min(yHi,xHi), adds only
    consequences of y <= x. The old-cube condition and z bounds are untouched.
    """
    x0, x1, y0, y1 = bounds
    return max(x0, y0), x1, y0, min(y1, x1)


def verify_tree(tree, rows):
    """Independent path-bound check; does not call the original children rule."""
    nodes = tree["nodes"]
    visited_nodes = set()
    order = []
    seen_rows = set()
    max_depth = 0

    def visit(ref, bounds, depth):
        nonlocal max_depth
        bounds = ordered_rectangle(bounds)
        require(bounds[0] < bounds[1] and bounds[2] < bounds[3], "Empty or face-only tree leaf")
        if ref < 0:
            row = -ref - 1
            require(0 <= row < len(rows) and row not in seen_rows, "Missing or repeated row ID")
            require(tuple(rows[row][:4]) == bounds, "Leaf path does not equal literal source rectangle")
            seen_rows.add(row)
            order.append(row)
            max_depth = max(max_depth, depth)
            return
        require(0 <= ref < len(nodes) and ref not in visited_nodes, "Repeated or invalid internal node")
        visited_nodes.add(ref)
        axis, cut, left, right = nodes[ref]
        require(axis in (0, 1) and isinstance(cut, int), "Invalid coordinate cut")
        require(left < ref and right < ref, "Not a postorder tree")
        x0, x1, y0, y1 = bounds
        if axis == 0:
            require(x0 < cut < x1, "x cut outside its actual parent")
            visit(left, (x0, cut, y0, y1), depth + 1)
            visit(right, (cut, x1, y0, y1), depth + 1)
        else:
            require(y0 < cut < y1, "y cut outside its actual parent")
            visit(left, (x0, x1, y0, cut), depth + 1)
            visit(right, (x0, x1, cut, y1), depth + 1)

    visit(tree["root"], (H, RHO, H, RHO), 0)
    require(visited_nodes == set(range(len(nodes))), "Unreachable internal node")
    require(seen_rows == set(range(len(rows))), "Source row not covered")
    require(len(nodes) + 1 == len(rows), "Full binary-tree count mismatch")
    return {"leaf_order": order, "binary_max_depth": max_depth}


def reject_tampering(tree, rows):
    """Concrete omission, duplicate-payment and wrong-boundary regression checks."""
    outcomes = {}
    mutations = {
        "omit_root_right_subtree": lambda t: t["nodes"][t["root"]].__setitem__(3, -1),
        "duplicate_root_left_subtree": lambda t: t["nodes"][t["root"]].__setitem__(3, t["nodes"][t["root"]][2]),
        "move_cut_by_one_original_unit": lambda t: t["nodes"][t["root"]].__setitem__(1, MU + 1),
    }
    for name, mutate in mutations.items():
        changed = {"root": tree["root"], "nodes": [n.copy() for n in tree["nodes"]]}
        mutate(changed)
        try:
            verify_tree(changed, rows)
        except ValueError:
            outcomes[name] = "REJECTED"
        else:
            raise ValueError(f"Accepted tampered witness: {name}")
    return outcomes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    trial, replay, children = read_inputs(args.repo)
    rows = trial["leaves"]
    require(len(rows) == 11308, "Wrong immutable row count")
    tree, stats = build_tree(rows, children)
    checked = verify_tree(tree, rows)
    require(stats["source_internal_nodes"] == replay["partition_internal_nodes"], "Original topology mismatch")
    require(stats["source_max_depth"] == replay["partition_max_depth"], "Original depth mismatch")
    require(checked["leaf_order"][0] == 0, "First actual leaf is not row0")
    left = [i for i, r in enumerate(rows) if r[1] <= CUT]
    right = [i for i, r in enumerate(rows) if r[0] >= CUT]
    crossing = [i for i, r in enumerate(rows) if r[0] < CUT < r[1]]
    require(left == [0] and right == list(range(1, len(rows))) and not crossing, "Wrong residual cut binding")
    require(tuple(rows[0][:4]) == (H, CUT, H, CUT), "row0 differs from accepted leaf0")
    charges = [int(r[4]) for r in rows]
    require(all(n >= 0 for n in charges), "Unexpected signed candidate charge")
    require(sum(charges) == int(trial["upper_numerator"]), "Original candidate sum mismatch")
    remaining = sum(charges[i] for i in right)
    hybrid = ACCEPTED_LEAF0 + remaining
    witness = {
        "format": "F031_ClosedCutTree_postorder_v1",
        "status": "EXACT_DATA_WITNESS_NOT_LEAN_VERIFIED",
        "source_commit": BASE, "source_archive": ARCHIVE,
        "trial2_sha256": TRIAL_SHA, "coordinate_denominator": DEN,
        "reference_encoding": "r>=0: nodes[r]=[axis,cut,left,right]; r<0: source row -r-1",
        "semantics": "Use existing ClosedCutTree.split axis cut; start at compactRegion; retain closed children.",
        **tree,
    }
    plain = (json.dumps(witness, separators=(",", ":"), sort_keys=True) + "\n").encode()
    buffer = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buffer, mtime=0) as stream:
        stream.write(plain)
    packed = buffer.getvalue()
    report = {
        "status": "EXACT_TREE_AND_RESIDUAL_DATA_CHECK_PASS_NOT_LEAN_CERTIFICATE",
        "active_phase": "S1 b=3/4; unchanged frozen F031 and S2 statements",
        "classification": "SOURCE_INSTANTIATION_CONCRETE_PARTITION_DATA",
        "existing_tree_consumer": "ImbalancedChen.OriginalThirdCompactPartitionSourceOnly.integral_eq_sum_closedLeaves",
        "pending_residual_consumer": "ImbalancedChen.P4AOriginalCompactLeaf0Assembly.actualCompactThird_eq_leaf0_add_remainder",
        "actual_cost_consumer": "ImbalancedChen.P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact",
        "base_commit": BASE, "archive_sha256": ARCHIVE_SHA, "trial2_sha256": TRIAL_SHA,
        "producer_sha256": PRODUCER_SHA, "historical_replay_reused": True,
        "historical_numeric_replay_rerun": False, "new_sieve_or_primitive_intervals_evaluated": 0,
        "source_rows": len(rows), **stats, "binary_internal_nodes": len(tree["nodes"]),
        "binary_max_depth": checked["binary_max_depth"],
        "each_source_leaf_reached_once": True, "every_path_matches_original_ordered_rectangle": True,
        "leaf_order_is_original_row_order": checked["leaf_order"] == list(range(len(rows))),
        "leaf_order_sha256": sha(json.dumps(checked["leaf_order"], separators=(",", ":")).encode()),
        "cut": {"numerator": CUT, "denominator": DEN, "rational": "1617/102400"},
        "left_rows": left, "residual_row_id_range": [1, len(rows)-1],
        "residual_row_count": len(right), "crossing_rows": crossing,
        "upper_denominator": str(Q80), "original_candidate_numerator": str(sum(charges)),
        "original_row0_candidate_numerator": str(charges[0]),
        "residual_candidate_numerator": str(remaining), "accepted_leaf0_numerator": str(ACCEPTED_LEAF0),
        "hybrid_candidate_numerator": str(hybrid),
        "quoted_compact_numerator": str(QUOTED_COMPACT),
        "strict_original_endpoint_numerator_margin": str(QUOTED_COMPACT-hybrid),
        "original_endpoint_scalar_screen_pass": hybrid < QUOTED_COMPACT,
        "candidate_inner_pieces": sum(r[5] for r in rows),
        "residual_inner_pieces": sum(rows[i][5] for i in right),
        "tampered_witness_checks": reject_tampering(tree, rows),
        "witness_file": "closed-cut-tree.json.gz", "witness_sha256": sha(packed),
        "uncompressed_witness_sha256": sha(plain), "witness_bytes": len(packed),
        "new_lean_verified_coverage": 0, "new_closed_frozen_formulas": 0, "new_closed_S1_roots": 0,
        "F031": "OPEN", "F037": "OPEN",
        "strict_compile": "NOT_RUN_COMPILER_UNAVAILABLE",
        "independent_kernel": "NOT_RUN",
        "transitive_axiom_and_declaration_audit": "NOT_RUN",
        "remaining_lean_obligations": [
            "Elaborate the fixed tree as the existing ClosedCutTree; prove literal-source identity.",
            "Prove each normalized path's exact leafRegion identity on compactRegion; Python checks are not proof terms.",
            "Connect the original integral_eq_sum_closedLeaves theorem with the leaf-row permutation.",
            "Combine that exact equality with the pending leaf0 exact split to identify the residual integral sum.",
            "Accept actual numerical upper bounds for the required residual leaves and the exact sum.",
            "Run pinned strict build, independent kernel, transitive axioms and actual declaration-DAG audit."
        ],
        "script_sha256": sha(Path(__file__).read_bytes()),
    }
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out/"closed-cut-tree.json.gz").write_bytes(packed)
    (args.out/"SCREEN.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ["status", "source_rows", "binary_internal_nodes",
        "residual_row_count", "hybrid_candidate_numerator", "witness_bytes", "witness_sha256"]}, indent=2))


if __name__ == "__main__":
    main()
