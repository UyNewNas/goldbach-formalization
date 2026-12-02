"""Prepare only root 7 left's five-leaf check and its existing-root assembly.

The complete right subtree is consumed through the existing 128-leaf theorem.
This writes candidates only; no compiler or numerical producer is called.
"""
from pathlib import Path
import hashlib
import json

from generate_source_subtrees import source_children, box

HERE = Path(__file__).resolve().parent
OUT = HERE / "small_roots"
BASE = "ImbalancedChen.P2OriginalCompactQ80SmallRootsData"
CHECK = "ImbalancedChen.P2OriginalCompactQ80SmallRoots"


def main():
    manifest = json.loads((HERE / "actual_small_roots.json").read_text())
    block = next(b for b in manifest["blocks"] if b["id"] == "Root07Left")
    assert block["leaf_count"] == 5
    bits = (HERE.parent.parent / "f031-forest/full-2000000/forest_preorder.bits").read_bytes()
    assert hashlib.sha256(bits).hexdigest() == manifest["source_topology_sha256"]
    rows, nodes, postorder = block["rows"], [], []

    def parse(cell, pos, next_leaf):
        i = len(nodes)
        node = {"cell": cell}
        nodes.append(node)
        if (bits[pos // 8] >> (pos % 8)) & 1:
            left, right = source_children(cell)
            li, pos, next_leaf = parse(left, pos + 1, next_leaf)
            ri, pos, next_leaf = parse(right, pos, next_leaf)
            node.update(left=li, right=ri, upper=nodes[li]["upper"] + nodes[ri]["upper"])
        else:
            row = rows[next_leaf]
            assert row["cell"] == list(cell)
            assert row["preorder_leaf_index"] == block["first_preorder_leaf"] + next_leaf
            node.update(leaf=next_leaf, upper=row["upper"])
            pos, next_leaf = pos + 1, next_leaf + 1
        postorder.append(i)
        return i, pos, next_leaf

    _, end, count = parse(tuple(block["root_cell"]), block["first_bit"], 0)
    assert count == 5 and end == block["first_bit"] + block["bit_count"]
    assert nodes[0]["upper"] == block["upper_sum"]
    numerical = f'''import ImbalancedChen.P2OriginalCompactQ80SmallRootsData
import ImbalancedChen.P2OriginalCompactQ80CertifiedReader
import ImbalancedChen.P2OriginalCompactQ80CertifiedWidth

/-! Candidate finite acceptance for root 7 left's five actual terminal rows.
The other 632 new rows are data only in this first bounded check. -/
namespace {CHECK}
open P2OriginalCompactQ80LeafUpperCertificate
open P2OriginalCompactQ80CertifiedReader
open P2OriginalCompactQ80CertifiedWidth
open P2OriginalCompactQ80EncloserSourceOnly

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Root07Left
abbrev rows := P2OriginalCompactQ80SmallRootsData.Root07Left.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end Root07Left
end {CHECK}

#print axioms {CHECK}.Root07Left.checked
#print axioms {CHECK}.Root07Left.source_upper_le
'''
    num_path = OUT / "P2OriginalCompactQ80SmallRoots.lean"
    num_path.write_text(numerical)

    module = "ImbalancedChen.P2OriginalCompactForestRoot07Left"
    data = BASE + ".Root07Left"
    check = CHECK + ".Root07Left"
    lines = ["import ImbalancedChen.P2OriginalCompactForestUpperAssembly",
             "import ImbalancedChen.P2OriginalCompactQ80SmallRoots",
             "import Mathlib.Tactic.FinCases", "",
             "/-! Actual source root 7, left child: five terminal leaves 5593..5597.",
             "Preorder bits [11180,11189). Reuses one finite numerical batch.",
             "Candidate only; this theorem does not assert a full forest endpoint. -/",
             f"namespace {module}", "",
             "open P2OriginalCompactQ80EncloserSourceOnly",
             "open P2OriginalAdaptiveSourceSplitSourceOnly",
             "open P2OriginalPriorityForestLedgerSourceOnly",
             "open P2OriginalCompactForestUpperAssembly", "",
             "set_option maxRecDepth 12000", "set_option maxHeartbeats 2000000",
             "attribute [local irreducible] enclose", "",
             "theorem source_tree_upper :",
             f"    ∃ tree : SourceTree enclose {data}.rootCell,",
             f"      upperSum (treeEntries tree) ≤ {data}.candidateUpperSum := by"]
    for i, node in enumerate(nodes):
        lines.append(f"  let c{i:04d} : RawBox := {box(node['cell'])}")
    lines += [f"  have hRows := {check}.source_upper_le",
              f"  simp only [{check}.rows, {data}.rows, List.forall_mem_cons] at hRows",
              "  rcases hRows with ⟨hRow0000, hRow0001, hRow0002, hRow0003, hRow0004, _⟩"]
    for i in postorder:
        node, c, h = nodes[i], f"c{i:04d}", f"hNode{i:04d}"
        u = node["upper"]
        lines += [f"  have {h} : ∃ tree : SourceTree enclose {c},",
                  f"      upperSum (treeEntries tree) ≤ {u} := by"]
        if "leaf" in node:
            lines.append(f"    exact leaf_upper (enclose := enclose) {c} {u} hRow{node['leaf']:04d}")
        else:
            li, ri = node["left"], node["right"]
            lu, ru = nodes[li]["upper"], nodes[ri]["upper"]
            lines += [f"    have hLeft : sourceLeft {c} = c{li:04d} := by",
                      "      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl",
                      f"    have hRight : sourceRight {c} = c{ri:04d} := by",
                      "      apply Prod.ext <;> funext i <;> fin_cases i <;> rfl",
                      f"    simpa only [show ({lu} : ℤ) + {ru} = {u} by decide] using",
                      f"      (split_upper (enclose := enclose) {c} (by decide) {lu} {ru}",
                      f"        (by rw [hLeft]; exact hNode{li:04d})",
                      f"        (by rw [hRight]; exact hNode{ri:04d}))"]
    lines += ["  exact hNode0000", "", "#print axioms source_tree_upper", "", f"end {module}", ""]
    left_path = OUT / "P2OriginalCompactForestRoot07Left.lean"
    left_path.write_text("\n".join(lines))

    complete = f'''import ImbalancedChen.P2OriginalCompactForestRoot07Left
import ImbalancedChen.P2OriginalCompactForestSubtree0128

/-! Complete original root 7. The right 128-leaf subtree is reused once.
The one parent split has the original axis, midpoint, and both exact children.
This is one complete initial-root witness, not the 21-root compact endpoint. -/
namespace ImbalancedChen.P2OriginalCompactForestRoot07

open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalAdaptiveSourceSplitSourceOnly
open P2OriginalPriorityForestLedgerSourceOnly
open P2OriginalCompactForestUpperAssembly

attribute [local irreducible] enclose

theorem source_tree_upper :
    ∃ tree : SourceTree enclose {BASE}.Root07.rootCell,
      upperSum (treeEntries tree) ≤ {BASE}.Root07.candidateUpperSum := by
  let c := {BASE}.Root07.rootCell
  have hLeft : sourceLeft c = {BASE}.Root07Left.rootCell := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  have hRight : sourceRight c =
      P2OriginalCompactQ80LeafUpperBenchmark0128Data.rootCell := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  have hL : ∃ tree : SourceTree enclose (sourceLeft c),
      upperSum (treeEntries tree) ≤ 34604388491144139 := by
    rw [hLeft]
    exact P2OriginalCompactForestRoot07Left.source_tree_upper
  have hR : ∃ tree : SourceTree enclose (sourceRight c),
      upperSum (treeEntries tree) ≤ 1222600055494654616 := by
    rw [hRight]
    exact P2OriginalCompactForestSubtree0128.source_tree_upper
  have h := split_upper (enclose := enclose) c (by decide)
    34604388491144139 1222600055494654616 hL hR
  unfold {BASE}.Root07.candidateUpperSum
  simpa only [show (34604388491144139 : ℤ) + 1222600055494654616 =
    1257204443985798755 by decide] using h

#print axioms source_tree_upper
end ImbalancedChen.P2OriginalCompactForestRoot07
'''
    complete_path = OUT / "P2OriginalCompactForestRoot07.lean"
    complete_path.write_text(complete)
    report = {"status": "GENERATED_NOT_COMPILED", "new_leaf_checks": 5,
              "reused_leaf_count": 128, "complete_root_leaf_count": 133,
              "files": [{"path": str(p), "sha256": hashlib.sha256(p.read_bytes()).hexdigest()}
                        for p in (num_path, left_path, complete_path)]}
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
