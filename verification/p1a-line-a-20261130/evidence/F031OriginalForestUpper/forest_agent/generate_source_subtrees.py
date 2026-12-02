"""Generate finite SourceTree upper witnesses for the frozen actual F031 pilots.

Consumes the existing numerical benchmark's source_upper_le theorem.  The
generated Lean never evaluates enclose, point, logarithms, or the numerical
batch checker.  It only extracts the already proved leaf inequalities and
uses the accepted leaf_upper/split_upper combinators with literal source
children and integer midpoint-width proofs.

Usage: python generate_source_subtrees.py [all|boundary_three_leaves|jensen_128|jensen_512|jensen_1024]
P1 compilation remains the root agent's responsibility.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
TASK = HERE.parent
DATA = TASK.parent / "f031-forest" / "full-2000000"
SUFFIX = {
    "boundary_three_leaves": "0003",
    "jensen_128": "0128",
    "jensen_512": "0512",
    "jensen_1024": "1024",
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def box(c):
    x0, x1, y0, y1, z0, z1 = c
    return f"(![{x0}, {y0}, {z0}], ![{x1}, {y1}, {z1}])"


def source_children(c):
    axis = 0
    for candidate in (1, 2):
        if ((c[2*candidate+1] - c[2*candidate]) * c[2*axis] >
                (c[2*axis+1] - c[2*axis]) * c[2*candidate]):
            axis = candidate
    j = 2 * axis
    assert c[j] + 2 <= c[j+1]
    mid = (c[j] + c[j+1]) // 2
    left, right = list(c), list(c)
    left[j+1], right[j] = mid, mid
    return tuple(left), tuple(right)


def generate(block, bits, receipt):
    def bit(i):
        assert 0 <= i < receipt["topology_bits"]
        return (bits[i // 8] >> (i % 8)) & 1

    def skip_tree(i):
        pending, leaves = 1, 0
        while pending:
            v = bit(i)
            i += 1
            pending += 1 if v else -1
            leaves += not v
        return i, leaves

    # Bind the selected subtree back to its original root and L/R address.
    root = receipt["roots"][block["root_index"]]
    c, start, first = tuple(root["cell"]), root["first_bit"], root["first_leaf"]
    for side in block["path"]:
        assert bit(start) == 1
        left, right = source_children(c)
        if side == "L":
            c, start = left, start + 1
        else:
            assert side == "R"
            start, skipped = skip_tree(start + 1)
            first += skipped
            c = right
    assert c == tuple(block["root_cell"])
    assert (start, first) == (block["first_bit"], block["first_preorder_leaf"])

    rows = block["rows"]
    with gzip.open(DATA / "forest_leaf_bounds.i128le.gz", "rb") as f:
        f.seek(first * 32)
        bound_bytes = f.read(32 * len(rows))
    assert hashlib.sha256(bound_bytes).hexdigest() == block["bounds_slice_uncompressed_sha256"]

    nodes, postorder = [], []

    def parse(cell, pos, local_leaf):
        index = len(nodes)
        node = {"index": index, "cell": cell}
        nodes.append(node)
        if bit(pos) == 0:
            row = rows[local_leaf]
            assert tuple(row["cell"]) == cell
            assert row["preorder_leaf_index"] == first + local_leaf
            offset = local_leaf * 32
            lo = int.from_bytes(bound_bytes[offset:offset+16], "little", signed=True)
            hi = int.from_bytes(bound_bytes[offset+16:offset+32], "little", signed=True)
            assert (lo, hi) == (row["lower"], row["upper"])
            node.update(leaf=local_leaf, upper=hi)
            postorder.append(index)
            return index, pos + 1, local_leaf + 1
        left_cell, right_cell = source_children(cell)
        li, next_pos, next_leaf = parse(left_cell, pos + 1, local_leaf)
        ri, next_pos, next_leaf = parse(right_cell, next_pos, next_leaf)
        node.update(left=li, right=ri, upper=nodes[li]["upper"] + nodes[ri]["upper"])
        postorder.append(index)
        return index, next_pos, next_leaf

    _, end, consumed = parse(c, start, 0)
    assert end == start + block["bit_count"]
    assert consumed == block["leaf_count"] == len(rows)
    assert len(nodes) == 2 * len(rows) - 1
    assert nodes[0]["upper"] == block["upper_sum"]

    suffix = SUFFIX[block["id"]]
    module = "P2OriginalCompactForestSubtree" + suffix
    bench = "P2OriginalCompactQ80LeafUpperBenchmark" + suffix
    bench_ns = "ImbalancedChen." + bench
    data_ns = bench_ns + "Data"
    lines = [
        "import ImbalancedChen.P2OriginalCompactForestUpperAssembly",
        "import ImbalancedChen." + bench,
        "import Mathlib.Tactic.FinCases",
        "",
        "/-!",
        "Actual complete F031 source subtree; finite structural candidate.",
        f"Frozen root {block['root_index']}, path {block['path'] or '(root)'}.",
        f"Preorder bits [{start}, {end}); leaves [{first}, {first + consumed}).",
        f"All {consumed} leaf bounds are extracted from {bench}.source_upper_le.",
        "The generated proof performs no new numerical enclosure evaluation.",
        "Both original source children and every midpoint-width guard are checked.",
        "This is one subtree witness, not a full-forest or integral endpoint claim.",
        "-/",
        "namespace ImbalancedChen." + module,
        "",
        "open P2OriginalCompactQ80EncloserSourceOnly",
        "open P2OriginalAdaptiveSourceSplitSourceOnly",
        "open P2OriginalPriorityForestLedgerSourceOnly",
        "open P2OriginalCompactForestUpperAssembly",
        "",
        "set_option maxRecDepth 12000",
        "set_option maxHeartbeats 2000000",
        "attribute [local irreducible] enclose",
        "",
        "theorem source_tree_upper :",
        f"    ∃ tree : SourceTree enclose {data_ns}.rootCell,",
        f"      upperSum (treeEntries tree) ≤ {data_ns}.candidateUpperSum := by",
    ]
    for node in nodes:
        lines.append(f"  let c{node['index']:04d} : RawBox := {box(node['cell'])}")
    lines += [
        f"  have hRows := {bench_ns}.source_upper_le",
        f"  simp only [{bench_ns}.rows, {data_ns}.rows,",
        "    List.forall_mem_cons] at hRows",
    ]
    names = [f"hRow{i:04d}" for i in range(consumed)] + ["_"]
    # Break the nested conjunction pattern into readable lines.
    chunks = [", ".join(names[i:i+8]) for i in range(0, len(names), 8)]
    lines.append("  rcases hRows with ⟨" + (",\n    ".join(chunks)) + "⟩")
    for index in postorder:
        node = nodes[index]
        c_name, h_name, upper = f"c{index:04d}", f"hNode{index:04d}", node["upper"]
        lines += [
            f"  have {h_name} : ∃ tree : SourceTree enclose {c_name},",
            f"      upperSum (treeEntries tree) ≤ {upper} := by",
        ]
        if "leaf" in node:
            lines += [
                f"    exact leaf_upper (enclose := enclose) {c_name} {upper} hRow{node['leaf']:04d}",
            ]
            continue
        li, ri = node["left"], node["right"]
        left_upper, right_upper = nodes[li]["upper"], nodes[ri]["upper"]
        lines += [
            f"    have hLeft : sourceLeft {c_name} = c{li:04d} := by",
            "      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl",
            f"    have hRight : sourceRight {c_name} = c{ri:04d} := by",
            "      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl",
            f"    simpa only [show ({left_upper} : ℤ) + {right_upper} = {upper} by decide] using",
            f"      (split_upper (enclose := enclose) {c_name} (by decide) {left_upper} {right_upper}",
            f"        (by rw [hLeft]; exact hNode{li:04d})",
            f"        (by rw [hRight]; exact hNode{ri:04d}))",
        ]
    lines += [
        "  exact hNode0000",
        "",
        "#print axioms source_tree_upper",
        "",
        "end ImbalancedChen." + module,
        "",
    ]
    target = HERE / (module + ".lean")
    target.write_text("\n".join(lines))
    return {
        "block": block["id"], "module": "ImbalancedChen." + module,
        "numerical_module": "ImbalancedChen." + bench,
        "path": str(target), "bytes": target.stat().st_size, "sha256": sha(target),
        "leaves": consumed, "splits": consumed - 1,
        "first_preorder_leaf": first, "upper_sum": nodes[0]["upper"],
        "proof_status": "GENERATED_NOT_COMPILED",
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("block", nargs="?", default="all", choices=["all", *SUFFIX])
    args = ap.parse_args()
    manifest_path = HERE / "actual_subtree_pilots.json"
    manifest = json.loads(manifest_path.read_text())
    receipt_path = DATA / "forest_receipt.json"
    assert sha(receipt_path) == manifest["source_forest_receipt_sha256"]
    receipt = json.loads(receipt_path.read_text())
    bits = (DATA / "forest_preorder.bits").read_bytes()
    assert hashlib.sha256(bits).hexdigest() == manifest["source_topology_sha256"]
    selected = [v for v in manifest["blocks"] if args.block in ("all", v["id"])]
    outputs = [generate(block, bits, receipt) for block in selected]
    report = {"generator_sha256": sha(Path(__file__)), "input_manifest_sha256": sha(manifest_path),
              "status": "GENERATED_SOURCE_TREE_UPPER_CANDIDATES_NOT_COMPILED", "outputs": outputs}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
