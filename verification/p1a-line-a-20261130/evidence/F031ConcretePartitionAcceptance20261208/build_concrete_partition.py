#!/usr/bin/env python3
"""Generate the original F031 geometry certificate in bounded concrete chunks.

No Lean compiler or numerical producer is invoked. Every chunk remains a
literal of the existing ClosedCutTree. Only the original four XY integers are
emitted. The 60 joins use already proved child equalities, never a whole-table
decide. An optional two-chunk pilot uses the original node 11305.
"""
from __future__ import annotations

import argparse
import collections
import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile


BASE = "0342e015d83ae2f2afbec67770dc90fa1a4e64d3"
ARCHIVE = (
    "verification/p1a-line-a-20261130/evidence/"
    "F031Primitive2DCandidate20261206/F031-primitive-2d-candidate-and-pilot.tar.gz"
)
ARCHIVE_SHA = "326b227693acf00efb53efc71bc7d5ef2f1c99045c924b32e48634bce205d989"
TRIAL_SHA = "32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf"
TREE_SHA = "4712b0c2ebb740bace93fff104cdce8a17cd54f7c2bdbd75ceed42fa5715da31"
DFS_IDS_SHA = "186a0518d532cff0c1aae82fddc3112051ad6bebfd0e8f099d558266f531d4bb"
DFS_XY_SHA = "cc4f415c5c58138ecf445439c5f06f870973efdaa7456abb498d1abda7acbdbd"
ROOT = 11306
PILOT_ROOT = 11305
DEN = 805306368000
LEAF_COUNT = 11308
LIMIT = 256
ROOT_BOUNDS = (8053063680, 159383552000, 8053063680, 159383552000)
FIRST_BOUNDS = (8053063680, 12716605440, 8053063680, 12716605440)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(data):
    return json.dumps(data, separators=(",", ":"), sort_keys=True).encode()


def literal(bounds):
    return "⟨" + ", ".join(map(str, bounds)) + "⟩"


def list_literal(rows):
    return "[\n  " + ",\n  ".join(literal(row) for row in rows) + "]"


def normalize(bounds):
    x0, x1, y0, y1 = bounds
    return (max(x0, y0), x1, y0, min(y1, x1))


def step(bounds, axis, cut, right):
    x0, x1, y0, y1 = bounds
    if axis == 0:
        return normalize((max(x0, cut), x1, y0, y1) if right else (x0, min(x1, cut), y0, y1))
    return normalize((x0, x1, max(y0, cut), y1) if right else (x0, x1, y0, min(y1, cut)))


def read_inputs(repo, tree_path):
    packed = tree_path.read_bytes()
    require(sha(packed) == TREE_SHA, "Fixed tree SHA256 mismatch")
    witness = json.loads(gzip.decompress(packed))
    require(witness["source_commit"] == BASE and witness["source_archive"] == ARCHIVE,
            "Witness source identity mismatch")
    require(witness["trial2_sha256"] == TRIAL_SHA and witness["coordinate_denominator"] == DEN,
            "Witness trial or denominator mismatch")
    require(witness["root"] == ROOT and len(witness["nodes"]) == LEAF_COUNT - 1,
            "Witness root or node count mismatch")
    archive_bytes = subprocess.check_output(["git", "show", f"{BASE}:{ARCHIVE}"], cwd=repo)
    require(sha(archive_bytes) == ARCHIVE_SHA, "Pinned original archive SHA256 mismatch")
    with tarfile.open(fileobj=io.BytesIO(archive_bytes), mode="r:gz") as archive:
        members = [m for m in archive.getmembers() if m.isfile() and Path(m.name).name == "trial2.json"]
        require(len(members) == 1, "Ambiguous original trial2 archive member")
        trial_bytes = archive.extractfile(members[0]).read()
    require(sha(trial_bytes) == TRIAL_SHA, "Pinned original trial2 SHA256 mismatch")
    rows = json.loads(trial_bytes)["leaves"]
    require(len(rows) == LEAF_COUNT and tuple(rows[0][:4]) == FIRST_BOUNDS,
            "Original row count or accepted row0 mismatch")
    require(all(len(r) >= 4 and all(type(x) is int for x in r[:4]) for r in rows),
            "Noninteger source XY field")
    return witness, rows


def build_model(witness, source_rows):
    nodes = witness["nodes"]
    counts = []
    for ref, (axis, cut, left, right) in enumerate(nodes):
        require(axis in (0, 1) and type(cut) is int, "Invalid original XY cut")
        require(type(left) is int and type(right) is int and left < ref and right < ref,
                "Invalid original postorder reference")
        require(left >= -LEAF_COUNT and right >= -LEAF_COUNT, "Invalid original leaf reference")
        counts.append((1 if left < 0 else counts[left]) + (1 if right < 0 else counts[right]))
    require(counts[ROOT] == LEAF_COUNT, "Original root leaf count mismatch")
    chunk_refs, top_refs, bounds_by_ref = [], [], {}

    def frontier(ref, bounds):
        require(ref >= 0 and ref not in bounds_by_ref, "Unexpected leaf/repeated frontier node")
        bounds_by_ref[ref] = bounds
        if counts[ref] <= LIMIT:
            chunk_refs.append(ref)
            return
        top_refs.append(ref)
        axis, cut, left, right = nodes[ref]
        frontier(left, step(bounds, axis, cut, False))
        frontier(right, step(bounds, axis, cut, True))

    frontier(ROOT, ROOT_BOUNDS)
    require(len(chunk_refs) == 61 and len(top_refs) == 60, "Unexpected fixed frontier size")
    visited = set(top_refs)
    seen_rows = set()
    chunks = {}

    def render(ref, bounds, row_ids, row_literals):
        if ref < 0:
            row_id = -ref - 1
            require(row_id not in seen_rows, "Repeated original row")
            original = tuple(source_rows[row_id][:4])
            require(original == normalize(bounds), "Normalized path differs from original literal row")
            seen_rows.add(row_id)
            row_ids.append(row_id)
            row_literals.append(original)
            return ".leaf"
        require(ref not in visited, "Repeated original internal node")
        visited.add(ref)
        axis, cut, left, right = nodes[ref]
        l = render(left, step(bounds, axis, cut, False), row_ids, row_literals)
        r = render(right, step(bounds, axis, cut, True), row_ids, row_literals)
        return f"(.split {axis} {cut} {l} {r})"

    all_ids, all_rows = [], []
    for ref in chunk_refs:
        row_ids, row_literals = [], []
        tree_literal = render(ref, bounds_by_ref[ref], row_ids, row_literals)
        require(len(row_ids) == counts[ref] <= LIMIT, "Chunk exceeds its fixed leaf bound")
        chunks[ref] = {"tree_literal": tree_literal, "row_ids": row_ids, "rows": row_literals}
        all_ids.extend(row_ids)
        all_rows.extend(row_literals)
    require(visited == set(range(len(nodes))), "Missing original tree node")
    require(seen_rows == set(range(LEAF_COUNT)), "Missing original row")
    require(all_ids[0] == 0 and all_rows[0] == FIRST_BOUNDS, "Wrong first actual leaf")
    require(sha(canonical(all_ids)) == DFS_IDS_SHA, "DFS row IDs differ from the original full certificate")
    require(sha(canonical(all_rows)) == DFS_XY_SHA, "DFS XY literals differ from the original full certificate")
    return {"nodes": nodes, "counts": counts, "chunk_refs": chunk_refs,
            "top_refs": sorted(top_refs), "bounds": bounds_by_ref, "chunks": chunks,
            "row_ids": all_ids, "rows": all_rows}


HELPERS = '''/-- Transport only the two literal four-integer child bounds, then append
the already proved child lists. No subtree list is evaluated here. -/
private theorem join_paths
    (j : Fin 3) (k : ℤ) (left right : ClosedCutTree)
    (b bl br : Bounds) (ls rs : List Bounds)
    (hbl : leftBounds b j k = bl) (hbr : rightBounds b j k = br)
    (hl : pathBounds left bl = ls) (hr : pathBounds right br = rs) :
    pathBounds (.split j k left right) b = ls ++ rs := by
  change pathBounds left (leftBounds b j k) ++
    pathBounds right (rightBounds b j k) = ls ++ rs
  exact congrArg₂ List.append
    ((congrArg (pathBounds left) hbl).trans hl)
    ((congrArg (pathBounds right) hbr).trans hr)

private theorem join_xy
    (j : Fin 3) (k : ℤ) (left right : ClosedCutTree)
    (hj : decide (j = 0 ∨ j = 1) = true)
    (hl : xyCuts left = true) (hr : xyCuts right = true) :
    xyCuts (.split j k left right) = true := by
  change (decide (j = 0 ∨ j = 1) && (xyCuts left && xyCuts right)) = true
  rw [hj, hl, hr]
  decide

private theorem join_length
    (ls rs : List Bounds) (nl nr : Nat)
    (hl : ls.length = nl) (hr : rs.length = nr) :
    (ls ++ rs).length = nl + nr := by
  rw [List.length_append, hl, hr]

'''


def header(namespace, scope):
    return f'''import ImbalancedChen.P4AOriginalCompactPartitionIntegration

/-!
{scope}
All tree constructors and XY row literals come from the pinned original data.
Ordinary decide is bounded to at most 256 leaves, one four-integer boundary,
or one axis. Top-level list equalities and lengths use child proof terms.
No numerical tail estimate or candidate charge is asserted.
-/

namespace {namespace}

noncomputable section
open Set MeasureTheory
open OriginalThirdCompactPartitionSourceOnly
open OriginalThirdFiniteReserveSourceOnly
open P4AOriginalCompactIntegerPartition
open P4AOriginalCompactPartitionIntegration
open P2OriginalCompactPrimitive2DLeaf
open P2OriginalCompactPrimitive2DSoundness
open P4AOriginalCompactLeaf0Split

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

''' + HELPERS


def render_chunk(model, ref):
    chunk = model["chunks"][ref]
    rows = chunk["rows"]
    result = f'''/-- Original complete subtree ref {ref}: {len(rows)} leaves. -/
def tree_{ref} : ClosedCutTree :=
  {chunk["tree_literal"]}

def bounds_{ref} : Bounds := {literal(model["bounds"][ref])}

'''
    if chunk["row_ids"][0] == 0:
        result += f'''def tailRows_{ref} : List Bounds := {list_literal(rows[1:])}

def rows_{ref} : List Bounds := firstBounds :: tailRows_{ref}

'''
    else:
        result += f'''def rows_{ref} : List Bounds := {list_literal(rows)}

'''
    return result + f'''theorem xy_{ref} : xyCuts tree_{ref} = true := by decide

theorem paths_{ref} : pathBounds tree_{ref} bounds_{ref} = rows_{ref} := by decide

theorem length_{ref} : rows_{ref}.length = {len(rows)} := by decide

'''


def render_join(model, ref):
    axis, cut, left, right = model["nodes"][ref]
    return f'''/-- Original split ref {ref}; both children are already certified. -/
def tree_{ref} : ClosedCutTree := .split {axis} {cut} tree_{left} tree_{right}

def bounds_{ref} : Bounds := {literal(model["bounds"][ref])}

def rows_{ref} : List Bounds := rows_{left} ++ rows_{right}

theorem xy_{ref} : xyCuts tree_{ref} = true :=
  join_xy {axis} {cut} tree_{left} tree_{right} (by decide) xy_{left} xy_{right}

theorem paths_{ref} : pathBounds tree_{ref} bounds_{ref} = rows_{ref} :=
  join_paths {axis} {cut} tree_{left} tree_{right}
    bounds_{ref} bounds_{left} bounds_{right} rows_{left} rows_{right}
    (by decide) (by decide) paths_{left} paths_{right}

theorem length_{ref} : rows_{ref}.length = {model["counts"][ref]} :=
  join_length rows_{left} rows_{right} {model["counts"][left]} {model["counts"][right]}
    length_{left} length_{right}

'''


FULL_END = '''def fixedTree : ClosedCutTree := tree_11306

def fixedRows : List Bounds := rows_11306

def fixedTailRows : List Bounds := fixedRows.tail

theorem fixed_xyCuts : xyCuts fixedTree = true := xy_11306

theorem fixed_pathBounds : pathBounds fixedTree rootBounds = fixedRows := paths_11306

/-- Only the two-split left spine and the first cons constructor are reduced. -/
theorem fixedRows_head_cons : fixedRows = firstBounds :: fixedTailRows := by rfl

theorem fixedRows_length : fixedRows.length = 11308 := length_11306

theorem fixedTailRows_length : fixedTailRows.length = 11307 := by
  have hcons : (firstBounds :: fixedTailRows).length = 11308 :=
    (congrArg List.length fixedRows_head_cons).symm.trans fixedRows_length
  have hsucc : fixedTailRows.length + 1 = 11307 + 1 := by
    simpa only [List.length_cons] using hcons
  exact Nat.add_right_cancel hsucc

theorem fixed_closedLeaves :
    closedLeaves fixedTree compactRegion =
      fixedRows.map (fun b => leafRegion (toRect b)) := by
  have hregion : regionBounds = fun b : Bounds => leafRegion (toRect b) :=
    funext regionBounds_eq_leafRegion_toRect
  calc
    closedLeaves fixedTree compactRegion =
        closedLeaves fixedTree (regionBounds rootBounds) :=
      congrArg (closedLeaves fixedTree) region_rootBounds.symm
    _ = (pathBounds fixedTree rootBounds).map regionBounds :=
      closedLeaves_eq_map_pathBounds fixedTree rootBounds fixed_xyCuts
    _ = fixedRows.map regionBounds :=
      congrArg (List.map regionBounds) fixed_pathBounds
    _ = fixedRows.map (fun b => leafRegion (toRect b)) :=
      congrArg (fun f : Bounds → Set Point => fixedRows.map f) hregion

theorem originalCompactThird_eq_fixed_dfs_integrals :
    originalCompactThirdCorrection =
      (fixedRows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum :=
  originalCompactThird_eq_dfs_integrals fixedTree fixedRows fixed_xyCuts fixed_pathBounds

theorem leaf0Remainder_eq_fixed_dfs_tail :
    (∫ t in leaf0RemainderRegion, compactKernel t) =
      (fixedTailRows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum :=
  leaf0Remainder_eq_dfs_tail fixedTree fixedTailRows fixed_xyCuts
    (fixed_pathBounds.trans fixedRows_head_cons)

theorem originalCompactThird_le_leaf0_add_fixed_dfs_tail :
    originalCompactThirdCorrection ≤ q80 16125661723914382 +
      (fixedTailRows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum := by
  calc
    originalCompactThirdCorrection ≤ q80 16125661723914382 +
        (∫ t in leaf0RemainderRegion, compactKernel t) :=
      originalCompactThird_le_leaf0_add_remainder
    _ = q80 16125661723914382 +
        (fixedTailRows.map (fun b => ∫ t in leafRegion (toRect b), compactKernel t)).sum :=
      congrArg (fun value : ℝ => q80 16125661723914382 + value)
        leaf0Remainder_eq_fixed_dfs_tail

end
end ImbalancedChen.P4AOriginalCompactConcretePartition
'''


def full_source(model):
    return (header("ImbalancedChen.P4AOriginalCompactConcretePartition",
                   "F031 fixed original compact partition: 61 bounded literal chunks and 60 original splits.")
            + "".join(render_chunk(model, ref) for ref in model["chunk_refs"])
            + "".join(render_join(model, ref) for ref in model["top_refs"])
            + FULL_END)


def pilot_source(model):
    _axis, _cut, left, right = model["nodes"][PILOT_ROOT]
    require(left in model["chunks"] and right in model["chunks"], "Pilot is not exactly two chunks")
    first = model["chunks"][left]["rows"][0]
    return (header("ImbalancedChen.P4AOriginalCompactPartitionJoinPilot",
                   "F031 bounded composition pilot: original node 11305, joining 254 and 3 leaves.")
            + render_chunk(model, left) + render_chunk(model, right)
            + render_join(model, PILOT_ROOT) + f'''def pilotTree : ClosedCutTree := tree_11305

def pilotRoot : Bounds := bounds_11305

def pilotRows : List Bounds := rows_11305

def pilotTailRows : List Bounds := pilotRows.tail

def pilotFirstBounds : Bounds := {literal(first)}

theorem pilot_xyCuts : xyCuts pilotTree = true := xy_11305

theorem pilot_pathBounds : pathBounds pilotTree pilotRoot = pilotRows := paths_11305

theorem pilot_head_cons : pilotRows = pilotFirstBounds :: pilotTailRows := by rfl

theorem pilotRows_length : pilotRows.length = 257 := length_11305

theorem pilotTailRows_length : pilotTailRows.length = 256 := by
  have hcons : (pilotFirstBounds :: pilotTailRows).length = 257 :=
    (congrArg List.length pilot_head_cons).symm.trans pilotRows_length
  have hsucc : pilotTailRows.length + 1 = 256 + 1 := by
    simpa only [List.length_cons] using hcons
  exact Nat.add_right_cancel hsucc

theorem pilot_closedLeaves :
    closedLeaves pilotTree (regionBounds pilotRoot) = pilotRows.map regionBounds :=
  (closedLeaves_eq_map_pathBounds pilotTree pilotRoot pilot_xyCuts).trans
    (congrArg (List.map regionBounds) pilot_pathBounds)

end
end ImbalancedChen.P4AOriginalCompactPartitionJoinPilot
''')


def write_artifact(path, content):
    path.write_text(content, encoding="utf-8")
    return {"file": str(path), "sha256": sha(content.encode()), "bytes": len(content.encode())}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--tree", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--metadata", type=Path, required=True)
    parser.add_argument("--pilot-out", type=Path)
    parser.add_argument("--pilot-metadata", type=Path)
    args = parser.parse_args()
    require(bool(args.pilot_out) == bool(args.pilot_metadata), "Supply both pilot output paths")
    witness, rows = read_inputs(args.repo, args.tree)
    model = build_model(witness, rows)
    full = write_artifact(args.out, full_source(model))
    metadata = {
        "status": "CHUNKED_GEOMETRY_SOURCE_GENERATED_NOT_LEAN_COMPILED",
        "module": "ImbalancedChen.P4AOriginalCompactConcretePartition",
        "source_commit": BASE, "source_archive": ARCHIVE,
        "source_archive_sha256": ARCHIVE_SHA, "original_trial2_sha256": TRIAL_SHA,
        "tree_sha256": TREE_SHA, "tree_root": ROOT, "coordinate_denominator": DEN,
        "tree_internal_nodes": LEAF_COUNT - 1, "source_rows": LEAF_COUNT,
        "tail_rows": LEAF_COUNT - 1, "chunks": len(model["chunk_refs"]),
        "top_splits": len(model["top_refs"]), "max_chunk_leaves": LIMIT,
        "chunk_leaf_histogram": dict(sorted(collections.Counter(model["counts"][r] for r in model["chunk_refs"]).items())),
        "chunk_refs_dfs": model["chunk_refs"], "top_refs_postorder": model["top_refs"],
        "chunk_details": [{"ref": ref, "leaves": model["counts"][ref],
                           "bounds": model["bounds"][ref],
                           "source_row_ids_dfs": model["chunks"][ref]["row_ids"]}
                          for ref in model["chunk_refs"]],
        "top_join_details": [{"ref": ref, "node": model["nodes"][ref],
                              "bounds": model["bounds"][ref]}
                             for ref in model["top_refs"]],
        "source_row_ids_dfs": model["row_ids"],
        "source_row_ids_dfs_sha256": DFS_IDS_SHA,
        "source_rows_xy_dfs_sha256": DFS_XY_SHA,
        "source_rows_xy_original_order_sha256": sha(canonical([r[:4] for r in rows])),
        "all_original_tree_nodes_reached_once_python_audit": True,
        "all_original_rows_reached_once_python_audit": True,
        "all_literal_rows_equal_original_normalized_paths_python_audit": True,
        "literal_rows_origin": "original trial2 leaves[source_row_id][:4]",
        "chunk_path_decide_count": 61, "top_path_decide_count": 0,
        "top_boundary_decide_count": 120,
        "whole_path_or_length_decide_count": 0,
        "fixedRows_definition": "same-shape append of original DFS chunk literals",
        "fixedTailRows_definition": "fixedRows.tail",
        "first_chunk_ref": model["chunk_refs"][0],
        "head_cons_reduction": "root 11306 -> left 11049 -> chunk 229 -> firstBounds cons",
        "source_artifact": full,
        "generator_sha256": sha(Path(__file__).read_bytes()),
        "max_rec_depth": 20000, "max_heartbeats": 4000000,
        "strict_compile": "NOT_RUN_BY_GENERATOR", "independent_kernel": "NOT_RUN_BY_GENERATOR",
        "new_numeric_certificates": 0, "candidate_charges_evaluated": 0,
        "F031": "OPEN", "F037": "OPEN",
    }
    if args.pilot_out:
        pilot = write_artifact(args.pilot_out, pilot_source(model))
        left, right = model["nodes"][PILOT_ROOT][2:]
        pilot_metadata = {
            "status": "BOUNDED_JOIN_PILOT_SOURCE_NOT_LEAN_COMPILED",
            "module": "ImbalancedChen.P4AOriginalCompactPartitionJoinPilot",
            "source_commit": BASE, "source_archive_sha256": ARCHIVE_SHA,
            "original_trial2_sha256": TRIAL_SHA, "tree_sha256": TREE_SHA,
            "root_ref": PILOT_ROOT, "root_node": model["nodes"][PILOT_ROOT],
            "root_bounds": model["bounds"][PILOT_ROOT],
            "child_refs": [left, right],
            "child_leaf_counts": [model["counts"][left], model["counts"][right]],
            "child_bounds": [model["bounds"][left], model["bounds"][right]],
            "leaf_count": 257, "internal_node_count": 256,
            "source_row_ids_dfs": model["chunks"][left]["row_ids"] + model["chunks"][right]["row_ids"],
            "whole_path_decide_count": 0, "top_boundary_decide_count": 2,
            "source_artifact": pilot, "generator_sha256": metadata["generator_sha256"],
            "new_numeric_certificates": 0,
        }
        args.pilot_metadata.write_text(json.dumps(pilot_metadata, indent=2) + "\n", encoding="utf-8")
        metadata["bounded_join_pilot"] = pilot
    args.metadata.write_text(json.dumps(metadata, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": metadata["status"], "chunks": metadata["chunks"],
                      "top_splits": metadata["top_splits"], "full": full,
                      "pilot": metadata.get("bounded_join_pilot"),
                      "new_numeric_certificates": 0}, indent=2))


if __name__ == "__main__":
    main()
