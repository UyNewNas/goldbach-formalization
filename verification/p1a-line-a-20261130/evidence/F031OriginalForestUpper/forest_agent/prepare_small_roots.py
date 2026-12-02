"""Extract the 637 new terminal rows needed for the selected F031 small roots.

Read only frozen topology, stored bounds, and the certified width input map.
No numerical producer, logarithm, source table, or enclosure is evaluated.
Root 7's right subtree is referenced through the existing 128-leaf witness.
"""
from pathlib import Path
import gzip
import hashlib
import json

from generate_source_subtrees import source_children, box

HERE = Path(__file__).resolve().parent
DATA = HERE.parent.parent / "f031-forest" / "full-2000000"
OUT = HERE / "small_roots"
ROOTS = (0, 1, 2, 3, 5, 9, 13, 15, 16, 17, 18, 19, 20)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    receipt_bytes = (DATA / "forest_receipt.json").read_bytes()
    assert digest(receipt_bytes) == "0cb3af1d45f68aad17b6810927d47a38ae49a2f0ae2323a2d1edba470bc0a0c8"
    receipt = json.loads(receipt_bytes)
    bits = (DATA / "forest_preorder.bits").read_bytes()
    assert digest(bits) == receipt["topology_sha256"]
    with gzip.open(DATA / "forest_leaf_bounds.i128le.gz", "rb") as f:
        bounds = f.read()
    assert len(bounds) == 32 * receipt["counts"]["leaves"]
    assert digest(bounds) == receipt["bounds_uncompressed_sha256"]
    width_bytes = (DATA.parent / "log_width_inputs.json").read_bytes()
    assert digest(width_bytes) == "5f3295d5ac2e187b1a9a0a54406dc39b266db60bd8160a7b75f336a3c477c690"
    widths = json.loads(width_bytes)
    width_ids = {(r["lo"], r["hi"]): r["id"] for r in widths["rows"]}
    pilots = json.loads((HERE / "actual_subtree_pilots.json").read_text())
    reused = next(b for b in pilots["blocks"] if b["id"] == "jensen_128")

    def bit(i):
        assert 0 <= i < receipt["topology_bits"]
        return (bits[i // 8] >> (i % 8)) & 1

    def extract(root_index, path, cell, first_bit, first_leaf, name):
        rows, nodes = [], []

        def parse(c, pos, first, address):
            node_index = len(nodes)
            node = {"path": address, "cell": list(c), "first_bit": pos,
                    "first_preorder_leaf": first, "row_start": len(rows)}
            nodes.append(node)
            if bit(pos) == 0:
                raw = bounds[first * 32:(first + 1) * 32]
                lo = int.from_bytes(raw[:16], "little", signed=True)
                hi = int.from_bytes(raw[16:], "little", signed=True)
                assert 0 <= lo <= hi
                row = {"preorder_leaf_index": first, "cell": list(c),
                       "lower": lo, "upper": hi,
                       "x_width_id": width_ids.get((c[0], c[1])),
                       "y_width_id": width_ids.get((c[2], c[3]))}
                if hi:
                    assert row["x_width_id"] is not None
                    assert row["y_width_id"] is not None
                rows.append(row)
                end, next_leaf, lower, upper = pos + 1, first + 1, lo, hi
            else:
                left_cell, right_cell = source_children(c)
                left, after_left, next_leaf = parse(left_cell, pos + 1, first, address + "L")
                right, end, next_leaf = parse(right_cell, after_left, next_leaf, address + "R")
                node["left"], node["right"] = left, right
                lower = nodes[left]["lower_sum"] + nodes[right]["lower_sum"]
                upper = nodes[left]["upper_sum"] + nodes[right]["upper_sum"]
            node.update(bit_count=end - pos, leaf_count=next_leaf - first,
                        lower_sum=lower, upper_sum=upper)
            return node_index, end, next_leaf

        _, end, next_leaf = parse(tuple(cell), first_bit, first_leaf, path)
        raw = bounds[first_leaf * 32:next_leaf * 32]
        root_node = nodes[0]
        result = {"id": name, "root_index": root_index, "path": path,
                  "root_cell": list(cell), "first_bit": first_bit,
                  "bit_count": end - first_bit, "first_preorder_leaf": first_leaf,
                  "last_preorder_leaf": next_leaf - 1, "leaf_count": len(rows),
                  "lower_sum": root_node["lower_sum"], "upper_sum": root_node["upper_sum"],
                  "zero_upper_leaves": sum(r["upper"] == 0 for r in rows),
                  "bounds_slice_uncompressed_sha256": digest(raw), "rows": rows}
        assert result["bit_count"] == 2 * len(rows) - 1
        assert sum(r["upper"] for r in rows) == result["upper_sum"]
        chunks = []

        def partition(i):
            node = nodes[i]
            if node["leaf_count"] <= 128:
                chunks.append({k: v for k, v in node.items() if k not in ("left", "right")})
            else:
                partition(node["left"])
                partition(node["right"])

        partition(0)
        result["maximal_source_subtrees_le_128"] = chunks
        assert sum(c["leaf_count"] for c in chunks) == len(rows)
        return result

    selections = []
    for root_index in ROOTS:
        root = receipt["roots"][root_index]
        selected = extract(root_index, "", root["cell"], root["first_bit"],
                           root["first_leaf"], f"Root{root_index:02d}")
        for key in ("bit_count", "leaf_count", "lower_sum", "upper_sum"):
            assert selected[key] == root[key]
        selections.append(selected)

    root7 = receipt["roots"][7]
    assert bit(root7["first_bit"]) == 1
    left_cell, right_cell = source_children(root7["cell"])
    left = extract(7, "L", left_cell, root7["first_bit"] + 1,
                   root7["first_leaf"], "Root07Left")
    assert left["leaf_count"] == 5
    assert reused["root_cell"] == list(right_cell)
    assert reused["first_bit"] == left["first_bit"] + left["bit_count"]
    assert reused["first_preorder_leaf"] == left["first_preorder_leaf"] + 5
    assert reused["leaf_count"] == 128
    for key in ("leaf_count", "lower_sum", "upper_sum"):
        assert left[key] + reused[key] == root7[key]
    assert 1 + left["bit_count"] + reused["bit_count"] == root7["bit_count"]
    selections.append(left)
    selections.sort(key=lambda b: b["first_preorder_leaf"])
    all_indices = [r["preorder_leaf_index"] for b in selections for r in b["rows"]]
    assert len(all_indices) == len(set(all_indices)) == 637
    assert not set(all_indices).intersection(range(reused["first_preorder_leaf"],
                                                  reused["last_preorder_leaf"] + 1))

    manifest = {"status": "FROZEN_CANDIDATE_ROWS_NOT_LEAN_VERIFIED",
                "source_forest_receipt_sha256": digest(receipt_bytes),
                "source_topology_sha256": digest(bits),
                "source_bounds_uncompressed_sha256": digest(bounds),
                "source_width_inputs_sha256": digest(width_bytes),
                "coordinate_order": "x0,x1,y0,y1,z0,z1",
                "index_convention": "zero-based preorder leaf/bit indices; last_preorder_leaf inclusive",
                "numeric_producer_executed": False, "new_leaf_rows": 637,
                "new_positive_rows": sum(r["upper"] > 0 for b in selections for r in b["rows"]),
                "new_zero_rows": sum(r["upper"] == 0 for b in selections for r in b["rows"]),
                "complete_roots_after_assembly": sorted([*ROOTS, 7]),
                "complete_root_leaf_count_after_assembly": 765,
                "reused_root07_right": {k: reused[k] for k in
                    ("root_index", "path", "root_cell", "first_bit", "bit_count",
                     "first_preorder_leaf", "last_preorder_leaf", "leaf_count", "lower_sum", "upper_sum")},
                "reused_theorem": "ImbalancedChen.P2OriginalCompactForestSubtree0128.source_tree_upper",
                "root07_complete_record": root7, "blocks": selections}
    OUT.mkdir(exist_ok=True)
    manifest_path = HERE / "actual_small_roots.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n")
    module = "P2OriginalCompactQ80SmallRootsData"
    lines = ["import ImbalancedChen.P2OriginalCompactQ80LeafUpperCertificate", "",
             "/-! Frozen terminal data for 637 new F031 leaves. No numerical acceptance claim.",
             "Root 7 right is supplied by the existing 128-leaf subtree and is not duplicated. -/",
             f"namespace ImbalancedChen.{module}",
             "open P2OriginalCompactQ80EncloserSourceOnly", ""]
    for block in selections:
        name = block["id"]
        lines += [f"namespace {name}",
                  f"def rootCell : RawBox := {box(block['root_cell'])}",
                  f"def firstPreorderLeaf : ℕ := {block['first_preorder_leaf']}",
                  f"def candidateUpperSum : ℤ := {block['upper_sum']}",
                  "def rows : List (RawBox × ℤ) := ["]
        for i, row in enumerate(block["rows"]):
            lines.append(f"  ({box(row['cell'])}, {row['upper']})" +
                         ("," if i + 1 < block["leaf_count"] else ""))
        lines += ["]", f"end {name}", ""]
    lines += ["namespace Root07",
              f"def rootCell : RawBox := {box(root7['cell'])}",
              f"def candidateUpperSum : ℤ := {root7['upper_sum']}",
              "end Root07", "", f"end ImbalancedChen.{module}", ""]
    data_path = OUT / (module + ".lean")
    data_path.write_text("\n".join(lines))
    print(json.dumps({"manifest": str(manifest_path), "manifest_sha256": digest(manifest_path.read_bytes()),
                      "data": str(data_path), "data_sha256": digest(data_path.read_bytes()),
                      "generator_sha256": digest(Path(__file__).read_bytes()),
                      "new_leaf_rows": len(all_indices),
                      "new_positive_rows": manifest["new_positive_rows"],
                      "new_zero_rows": manifest["new_zero_rows"],
                      "blocks": [{k: b[k] for k in ("id", "first_preorder_leaf", "leaf_count", "upper_sum")}
                                 for b in selections]}, indent=2))


if __name__ == "__main__":
    main()
