#!/usr/bin/env python3
"""Partition only the actual 128-leaf structural proof into small contexts.

The numerical theorem and all frozen data remain inputs. This generator reads
the original bits and saved bounds; it performs no numerical enclosure work.
It deliberately does not modify the original general subtree generator.
"""
import gzip
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
TASK = HERE.parent
FOREST = TASK / "forest_agent"
DATA = TASK.parent / "f031-forest" / "full-2000000"
CAP = 16
BENCH = "ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128"
ROWS = BENCH + "Data.rows"
MODULE = "ImbalancedChen.P2OriginalCompactForestSubtree0128"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def box(c):
    return f"(![{c[0]}, {c[2]}, {c[4]}], ![{c[1]}, {c[3]}, {c[5]}])"


def children(c):
    axis = 0
    for j in (1, 2):
        if ((c[2*j+1]-c[2*j])*c[2*axis] >
                (c[2*axis+1]-c[2*axis])*c[2*j]):
            axis = j
    j = 2*axis
    assert c[j] + 2 <= c[j+1]
    mid = (c[j]+c[j+1])//2
    left, right = list(c), list(c)
    left[j+1], right[j] = mid, mid
    return tuple(left), tuple(right)


def main():
    manifest_bytes = (FOREST / "actual_subtree_pilots.json").read_bytes()
    manifest = json.loads(manifest_bytes)
    block = next(b for b in manifest["blocks"] if b["id"] == "jensen_128")
    bits = (DATA / "forest_preorder.bits").read_bytes()
    assert sha(bits) == manifest["source_topology_sha256"]
    with gzip.open(DATA / "forest_leaf_bounds.i128le.gz", "rb") as f:
        f.seek(block["first_preorder_leaf"]*32)
        values = f.read(block["leaf_count"]*32)
    assert sha(values) == block["bounds_slice_uncompressed_sha256"]
    nodes = []

    def parse(c, pos, leaf):
        i = len(nodes)
        n = {"index": i, "cell": c, "first_leaf": leaf}
        nodes.append(n)
        if not ((bits[pos//8] >> (pos%8)) & 1):
            row = block["rows"][leaf]
            assert tuple(row["cell"]) == c
            assert row["preorder_leaf_index"] == block["first_preorder_leaf"]+leaf
            raw = values[leaf*32:(leaf+1)*32]
            assert row["lower"] == int.from_bytes(raw[:16], "little", signed=True)
            assert row["upper"] == int.from_bytes(raw[16:], "little", signed=True)
            n.update(leaf=leaf, count=1, upper=row["upper"], last_leaf=leaf+1)
            return i, pos+1, leaf+1
        lc, rc = children(c)
        li, pos, leaf = parse(lc, pos+1, leaf)
        ri, pos, leaf = parse(rc, pos, leaf)
        n.update(left=li, right=ri, count=nodes[li]["count"]+nodes[ri]["count"],
                 upper=nodes[li]["upper"]+nodes[ri]["upper"], last_leaf=leaf)
        return i, pos, leaf

    _, end, consumed = parse(tuple(block["root_cell"]), block["first_bit"], 0)
    assert end == block["first_bit"]+block["bit_count"]
    assert consumed == 128 and len(nodes) == 255
    assert nodes[0]["upper"] == block["upper_sum"]
    cuts = []

    def partition(i):
        n = nodes[i]
        if n["count"] <= CAP:
            cuts.append(i)
        else:
            partition(n["left"])
            partition(n["right"])

    partition(0)
    assert sum(nodes[i]["count"] for i in cuts) == 128
    cut_set = set(cuts)

    def local_order(i, stop_at_cuts):
        preorder, postorder = [], []
        def visit(j):
            preorder.append(j)
            n = nodes[j]
            if "left" in n and not (stop_at_cuts and j in cut_set):
                visit(n["left"])
                visit(n["right"])
            postorder.append(j)
        visit(i)
        return preorder, postorder

    lines = [
        "import ImbalancedChen.P2OriginalCompactForestUpperAssembly",
        "import ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128",
        "import Mathlib.Tactic.FinCases", "",
        "/-! Actual root 7 / R, bits [11189,11444), leaves [5598,5726).",
        "The same 128 accepted numerical bounds are grouped into real subtrees",
        "of at most 16 leaves. Private proofs have independent local contexts.",
        "Only original source children, width guards, and integer sums are checked.",
        "No leaf enclosure is recomputed. The public endpoint is unchanged. -/",
        "namespace " + MODULE, "",
        "open P2OriginalCompactQ80EncloserSourceOnly",
        "open P2OriginalAdaptiveSourceSplitSourceOnly",
        "open P2OriginalPriorityForestLedgerSourceOnly",
        "open P2OriginalCompactForestUpperAssembly", "",
        "set_option maxRecDepth 12000",
        "set_option maxHeartbeats 2000000",
        "attribute [local irreducible] enclose", "",
    ]

    def emit_body(root, top):
        preorder, postorder = local_order(root, top)
        for j in preorder:
            lines.append(f"  let c{j:04d} : RawBox := {box(nodes[j]['cell'])}")
        for j in postorder:
            n = nodes[j]
            c, h, u = f"c{j:04d}", f"hNode{j:04d}", n["upper"]
            lines.extend([
                f"  have {h} : ∃ tree : SourceTree enclose {c},",
                f"      upperSum (treeEntries tree) ≤ {u} := by",
            ])
            if top and j in cut_set:
                lines.append(f"    exact chunk{j:04d}")
            elif "leaf" in n:
                k = n["leaf"]
                lines.extend([
                    f"    have hi : {k} < {ROWS}.length := by decide",
                    f"    have hrow := {BENCH}.source_upper_le",
                    f"      ({ROWS}[{k}]'hi) (List.getElem_mem hi)",
                    f"    exact leaf_upper (enclose := enclose) {c} {u} hrow",
                ])
            else:
                li, ri = n["left"], n["right"]
                lu, ru = nodes[li]["upper"], nodes[ri]["upper"]
                for direction, ci in (("Left", li), ("Right", ri)):
                    lines.extend([
                        f"    have h{direction} : source{direction} {c} = c{ci:04d} := by",
                        "      apply Prod.ext <;> apply funext <;>",
                        "        exact Fin.cases (by rfl)",
                        "          (Fin.cases (by rfl)",
                        "            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))",
                    ])
                lines.extend([
                    f"    simpa only [show ({lu} : ℤ) + {ru} = {u} by decide] using",
                    f"      (split_upper (enclose := enclose) {c} (by decide) {lu} {ru}",
                    f"        (by rw [hLeft]; exact hNode{li:04d})",
                    f"        (by rw [hRight]; exact hNode{ri:04d}))",
                ])
        lines.extend([f"  exact hNode{root:04d}", ""])
        return len(preorder)

    contexts = []
    for i in cuts:
        n = nodes[i]
        lines.extend([
            f"private theorem chunk{i:04d} :",
            f"    ∃ tree : SourceTree enclose {box(n['cell'])},",
            f"      upperSum (treeEntries tree) ≤ {n['upper']} := by",
        ])
        count = emit_body(i, False)
        contexts.append({"root_node":i,"leaves":n["count"],"local_cells":count,
                         "first_local_leaf":n["first_leaf"],"last_local_leaf_exclusive":n["last_leaf"]})
    lines.extend([
        "theorem source_tree_upper :",
        f"    ∃ tree : SourceTree enclose {BENCH}Data.rootCell,",
        f"      upperSum (treeEntries tree) ≤ {BENCH}Data.candidateUpperSum := by",
    ])
    top_cells = emit_body(0, True)
    lines.extend(["#print axioms source_tree_upper", "", "end " + MODULE, ""])
    output = FOREST / "P2OriginalCompactForestSubtree0128.lean"
    data = "\n".join(lines).encode()
    output.write_bytes(data)
    report = {"status":"PARTITIONED_STRUCTURE_CANDIDATE_NOT_COMPILED",
              "input_manifest_sha256":sha(manifest_bytes),
              "source_topology_sha256":sha(bits),
              "bounds_slice_uncompressed_sha256":sha(values),
              "output_sha256":sha(data),"output_bytes":len(data),
              "generator_sha256":sha(Path(__file__).read_bytes()),
              "leaf_count":128,"split_count":127,"chunk_leaf_cap":CAP,
              "chunks":contexts,"top_level_local_cells":top_cells,
              "numeric_supplier":BENCH+".source_upper_le",
              "numeric_recomputed":False,"budget_increased":False,"new_closed_formulas":0}
    (HERE / "optimized_subtree128_manifest.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    main()
