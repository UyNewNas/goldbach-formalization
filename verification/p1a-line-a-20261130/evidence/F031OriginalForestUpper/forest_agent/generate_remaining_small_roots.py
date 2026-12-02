"""Generate the remaining thirteen small-root F031 certificate candidates.

The numerical module reuses the accepted reader/width refinement and the
existing frozen 637-row Data. Structural candidates use actual source
subtrees of at most sixteen leaves and consume only the numerical forall.
"""
from pathlib import Path
import argparse
import hashlib
import json

from generate_source_subtrees import source_children, box

HERE = Path(__file__).resolve().parent
OUT = HERE / "small_roots"
DATA_NS = "ImbalancedChen.P2OriginalCompactQ80SmallRootsData"
NUM_NS = "ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining"
ROOTS = (0, 1, 2, 3, 5, 9, 13, 15, 16, 17, 18, 19, 20)


def write_numeric(manifest):
    selections = [b for b in manifest["blocks"] if b["root_index"] in ROOTS]
    assert sum(b["leaf_count"] for b in selections) == 632
    assert [b["root_index"] for b in selections] == list(ROOTS)
    lines = ["import ImbalancedChen.P2OriginalCompactQ80SmallRootsData",
             "import ImbalancedChen.P2OriginalCompactQ80CertifiedReader",
             "import ImbalancedChen.P2OriginalCompactQ80CertifiedWidth", "",
             "/-! Candidate finite acceptance for thirteen complete original small roots.",
             "Each group independently checks its frozen terminal upper payments.",
             "The five root-7-left rows and existing right 128 rows are not repeated. -/",
             f"namespace {NUM_NS}", "",
             "open P2OriginalCompactQ80LeafUpperCertificate",
             "open P2OriginalCompactQ80CertifiedReader",
             "open P2OriginalCompactQ80CertifiedWidth",
             "open P2OriginalCompactQ80EncloserSourceOnly", "",
             "set_option maxRecDepth 16384", "set_option maxHeartbeats 2000000", ""]
    for block in selections:
        name = block["id"]
        lines += [f"namespace {name}",
                  f"abbrev rows := P2OriginalCompactQ80SmallRootsData.{name}.rows", "",
                  "theorem checked :",
                  "    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by",
                  "  decide +kernel", "",
                  "theorem source_upper_le :",
                  "    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=",
                  "  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked",
                  "", f"end {name}", ""]
    lines += [f"end {NUM_NS}", ""]
    for block in selections:
        lines += [f"#print axioms {NUM_NS}.{block['id']}.checked",
                  f"#print axioms {NUM_NS}.{block['id']}.source_upper_le"]
    lines.append("")
    path = OUT / "P2OriginalCompactQ80SmallRootsRemaining.lean"
    path.write_text("\n".join(lines))
    return path


def write_structure(manifest):
    """Bound every declaration by sixteen terminal rows or one parent split."""
    bits = (HERE.parent.parent / "f031-forest/full-2000000/forest_preorder.bits").read_bytes()
    assert hashlib.sha256(bits).hexdigest() == manifest["source_topology_sha256"]
    module = "ImbalancedChen.P2OriginalCompactForestSmallRoots"
    lines = ["import ImbalancedChen.P2OriginalCompactForestUpperAssembly",
             "import ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining", "",
             "/-! Candidate source-tree assembly for thirteen complete original small roots.",
             "Each private leaf block contains at most sixteen actual terminal leaves.",
             "Original source splits connect these blocks. Numerical upper bounds are",
             "read through List.getElem_mem from the already checked root-wise forall.",
             "No enclosure is recomputed and no complete 21-root endpoint is asserted. -/",
             f"namespace {module}", "",
             "open P2OriginalCompactQ80EncloserSourceOnly",
             "open P2OriginalAdaptiveSourceSplitSourceOnly",
             "open P2OriginalPriorityForestLedgerSourceOnly",
             "open P2OriginalCompactForestUpperAssembly", "",
             "set_option maxRecDepth 12000", "set_option maxHeartbeats 2000000",
             "attribute [local irreducible] enclose", ""]
    reports = []

    def child_equality(lhs, rhs, indent="    "):
        return [f"{indent}have {lhs[0]} : {lhs[1]} = {rhs} := by",
                f"{indent}  apply Prod.ext <;> apply funext <;>",
                f"{indent}    exact Fin.cases (by rfl) (Fin.cases (by rfl)",
                f"{indent}      (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))"]

    for block in manifest["blocks"]:
        if block["root_index"] not in ROOTS:
            continue
        name, rows, nodes, postorder = block["id"], block["rows"], [], []
        data, numeric = f"{DATA_NS}.{name}", f"{NUM_NS}.{name}"

        def parse(cell, pos, next_leaf):
            i = len(nodes)
            node = {"cell": cell, "first_row": next_leaf, "first_bit": pos}
            nodes.append(node)
            if (bits[pos // 8] >> (pos % 8)) & 1:
                left, right = source_children(cell)
                li, pos, next_leaf = parse(left, pos + 1, next_leaf)
                ri, pos, next_leaf = parse(right, pos, next_leaf)
                node.update(left=li, right=ri,
                            upper=nodes[li]["upper"] + nodes[ri]["upper"])
            else:
                row = rows[next_leaf]
                assert row["cell"] == list(cell)
                assert row["preorder_leaf_index"] == block["first_preorder_leaf"] + next_leaf
                node.update(leaf=next_leaf, upper=row["upper"])
                pos, next_leaf = pos + 1, next_leaf + 1
            node["leaf_count"] = next_leaf - node["first_row"]
            postorder.append(i)
            return i, pos, next_leaf

        _, end, count = parse(tuple(block["root_cell"]), block["first_bit"], 0)
        assert count == block["leaf_count"]
        assert end == block["first_bit"] + block["bit_count"]
        assert nodes[0]["upper"] == block["upper_sum"]
        declarations, chunks = [], []

        def select(i):
            if nodes[i]["leaf_count"] <= 16:
                chunks.append(i)
            else:
                select(nodes[i]["left"])
                select(nodes[i]["right"])
            declarations.append(i)

        select(0)
        assert sum(nodes[i]["leaf_count"] for i in chunks) == count
        lines += [f"namespace {name}", ""]

        def conclusion(i):
            node = nodes[i]
            return [f"private theorem subtree{i:04d}_upper :",
                    f"    ∃ tree : SourceTree enclose {box(node['cell'])},",
                    f"      upperSum (treeEntries tree) ≤ {node['upper']} := by"]

        for root_node in declarations:
            root = nodes[root_node]
            lines += conclusion(root_node)
            if root["leaf_count"] > 16:
                li, ri = root["left"], root["right"]
                lu, ru = nodes[li]["upper"], nodes[ri]["upper"]
                lines.append(f"  let c : RawBox := {box(root['cell'])}")
                lines += child_equality(("hLeft", "sourceLeft c"), box(nodes[li]["cell"]), "  ")
                lines += child_equality(("hRight", "sourceRight c"), box(nodes[ri]["cell"]), "  ")
                lines += [f"  simpa only [show ({lu} : ℤ) + {ru} = {root['upper']} by decide] using",
                          f"    (split_upper (enclose := enclose) c (by decide) {lu} {ru}",
                          f"      (by rw [hLeft]; exact subtree{li:04d}_upper)",
                          f"      (by rw [hRight]; exact subtree{ri:04d}_upper))", ""]
                continue

            active = []

            def collect(i):
                active.append(i)
                if "left" in nodes[i]:
                    collect(nodes[i]["left"])
                    collect(nodes[i]["right"])

            collect(root_node)
            active_set = set(active)
            assert len(active) == 2 * root["leaf_count"] - 1
            for i in active:
                lines.append(f"  let c{i:04d} : RawBox := {box(nodes[i]['cell'])}")
            for i in active:
                node = nodes[i]
                if "leaf" not in node:
                    continue
                j, u = node["leaf"], node["upper"]
                lines += [f"  have hRow{j:04d} : (enclose c{i:04d}).upper ≤ {u} := by",
                          f"    have hi : {j} < {data}.rows.length := by decide",
                          f"    have hh := {numeric}.source_upper_le",
                          f"      ({data}.rows[{j}]'hi) (List.getElem_mem hi)",
                          "    exact hh"]
            for i in postorder:
                if i not in active_set:
                    continue
                node, c, h = nodes[i], f"c{i:04d}", f"hNode{i:04d}"
                u = node["upper"]
                lines += [f"  have {h} : ∃ tree : SourceTree enclose {c},",
                          f"      upperSum (treeEntries tree) ≤ {u} := by"]
                if "leaf" in node:
                    lines.append(f"    exact leaf_upper (enclose := enclose) {c} {u} hRow{node['leaf']:04d}")
                    continue
                li, ri = node["left"], node["right"]
                lu, ru = nodes[li]["upper"], nodes[ri]["upper"]
                lines += child_equality(("hLeft", f"sourceLeft {c}"), f"c{li:04d}")
                lines += child_equality(("hRight", f"sourceRight {c}"), f"c{ri:04d}")
                lines += [f"    simpa only [show ({lu} : ℤ) + {ru} = {u} by decide] using",
                          f"      (split_upper (enclose := enclose) {c} (by decide) {lu} {ru}",
                          f"        (by rw [hLeft]; exact hNode{li:04d})",
                          f"        (by rw [hRight]; exact hNode{ri:04d}))"]
            lines += [f"  exact hNode{root_node:04d}", ""]

        lines += ["theorem source_tree_upper :",
                  f"    ∃ tree : SourceTree enclose {data}.rootCell,",
                  f"      upperSum (treeEntries tree) ≤ {data}.candidateUpperSum := by",
                  "  exact subtree0000_upper", "", f"end {name}", ""]
        reports.append({"root": block["root_index"], "leaves": count,
                        "leaf_blocks": len(chunks),
                        "max_leaf_block": max(nodes[i]["leaf_count"] for i in chunks),
                        "parent_declarations": len(declarations) - len(chunks),
                        "row_indices": [nodes[i]["leaf"] for i in range(len(nodes)) if "leaf" in nodes[i]]})
        assert reports[-1]["row_indices"] == list(range(count))
        del reports[-1]["row_indices"]
    lines += [f"end {module}", ""]
    lines += [f"#print axioms {module}.Root{r:02d}.source_tree_upper" for r in ROOTS]
    lines.append("")
    path = OUT / "P2OriginalCompactForestSmallRoots.lean"
    path.write_text("\n".join(lines))
    return path, reports


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("part", choices=("numeric", "structure"))
    args = ap.parse_args()
    manifest = json.loads((HERE / "actual_small_roots.json").read_text())
    reports = None
    if args.part == "numeric":
        path = write_numeric(manifest)
    else:
        path, reports = write_structure(manifest)
    report = {"status": "GENERATED_NOT_COMPILED", "path": str(path),
                      "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                      "blocks": 13, "leaf_rows": 632}
    if reports is not None:
        report["structural_blocks"] = reports
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
