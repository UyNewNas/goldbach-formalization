#!/usr/bin/env python3
"""Generate bounded real-subtree F031 upper checker candidates.

Only topology splitting and stored integer records are read here. This program
does not execute the original numerical producer or recompute any logarithm.
Each selected manifest is independently checked against the frozen preorder
bits, the exact relative-width split rule, and the stored bound byte slice.
The generated Lean checker must still compile and pass the independent kernel.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
from collections import Counter
from pathlib import Path


EXPECTED_HEAD = "de87ba29ee434c60d25ccca485e742a13ec88b53"
EXPECTED_TOPOLOGY = "bf122bfdf9ea6d9116478cfcdc0246084c82fd26e36210617e4795406a3858fd"
EXPECTED_WIDTH_INPUTS = "5f3295d5ac2e187b1a9a0a54406dc39b266db60bd8160a7b75f336a3c477c690"
EXPECTED_WIDTH_MAP = "4e91b1970e40f689f2ec3a84f2d6165c79bd0c3b5924354fd566f7745cba634e"
THETA = 481573208064
MODULE_PREFIX = "P2OriginalCompactQ80LeafUpperBenchmark"


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def split_cell(cell: list[int] | tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Original strict relative-width comparisons; earliest axis wins ties."""
    axis = 0
    for candidate in (1, 2):
        if ((cell[2*candidate+1] - cell[2*candidate]) * cell[2*axis] >
                (cell[2*axis+1] - cell[2*axis]) * cell[2*candidate]):
            axis = candidate
    midpoint = (cell[2*axis] + cell[2*axis+1]) // 2
    left, right = list(cell), list(cell)
    left[2*axis+1], right[2*axis] = midpoint, midpoint
    return tuple(left), tuple(right)


def box_term(cell: list[int] | tuple[int, ...]) -> str:
    return "(![" + ", ".join(map(str, cell[::2])) + "], ![" + ", ".join(map(str, cell[1::2])) + "])"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--forest", type=Path, default=Path("f031-forest/full-2000000"))
    ap.add_argument("--widths", type=Path, default=Path("f031-forest/log_width_inputs.json"))
    ap.add_argument("--selection", type=Path,
                    default=Path("f031-close/forest_agent/actual_subtree_pilots.json"))
    ap.add_argument("--output", type=Path, default=Path("f031-close/leaf_agent"))
    args = ap.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)

    selection_bytes = args.selection.read_bytes()
    selection = json.loads(selection_bytes)
    receipt_bytes = (args.forest / "forest_receipt.json").read_bytes()
    receipt = json.loads(receipt_bytes)
    bits = (args.forest / "forest_preorder.bits").read_bytes()
    assert sha(bits) == EXPECTED_TOPOLOGY == receipt["topology_sha256"]
    assert selection["source_topology_sha256"] == EXPECTED_TOPOLOGY
    assert selection["source_forest_receipt_sha256"] == sha(receipt_bytes)
    assert (selection["source_bounds_uncompressed_sha256"] ==
            receipt["bounds_uncompressed_sha256"])

    width_bytes = args.widths.read_bytes()
    assert sha(width_bytes) == EXPECTED_WIDTH_INPUTS
    widths = json.loads(width_bytes)
    assert widths["input_map_sha256"] == EXPECTED_WIDTH_MAP
    width_by_id = {r["id"]: (r["lo"], r["hi"]) for r in widths["rows"]}

    def bit(i: int) -> int:
        assert 0 <= i < receipt["topology_bits"]
        return (bits[i >> 3] >> (i & 7)) & 1

    def skip_subtree(i: int) -> tuple[int, int]:
        remaining, leaves = 1, 0
        while remaining:
            is_split = bit(i)
            i += 1
            if is_split:
                remaining += 1
            else:
                remaining -= 1
                leaves += 1
        return i, leaves

    report = {
        "status": "CANDIDATE_BOUNDED_NUMERIC_CHECKS_NOT_LEAN_VERIFIED",
        "source_head": EXPECTED_HEAD,
        "new_closed_formulas": 0,
        "selection_manifest_sha256": sha(selection_bytes),
        "forest_receipt_sha256": sha(receipt_bytes),
        "topology_sha256": sha(bits),
        "width_input_map_sha256": EXPECTED_WIDTH_MAP,
        "original_producer_executed": False,
        "p1_executed": False,
        "scope": "Exact upper-only finite checker pilots on four complete actual subtrees; no whole-forest or F031 closure.",
        "blocks": [],
    }

    with gzip.open(args.forest / "forest_leaf_bounds.i128le.gz", "rb") as bounds:
        for block in selection["blocks"]:
            root = receipt["roots"][block["root_index"]]
            cell = tuple(root["cell"])
            first_bit, first_leaf = root["first_bit"], root["first_leaf"]
            for turn in block["path"]:
                assert turn in "LR" and bit(first_bit) == 1
                left, right = split_cell(cell)
                first_bit += 1
                if turn == "L":
                    cell = left
                else:
                    first_bit, skipped = skip_subtree(first_bit)
                    first_leaf += skipped
                    cell = right
            assert list(cell) == block["root_cell"]
            assert first_bit == block["first_bit"]
            assert first_leaf == block["first_preorder_leaf"]

            bounds.seek(first_leaf * 32)
            slice_bytes = bounds.read(block["leaf_count"] * 32)
            assert len(slice_bytes) == block["leaf_count"] * 32
            assert sha(slice_bytes) == block["bounds_slice_uncompressed_sha256"]

            stack = [cell]
            pos, leaf = first_bit, 0
            classification = Counter()
            used_width_ids = set()
            while stack:
                current = stack.pop()
                is_split = bit(pos)
                pos += 1
                if is_split:
                    left, right = split_cell(current)
                    stack.extend((right, left))
                    continue
                row = block["rows"][leaf]
                assert list(current) == row["cell"]
                assert row["preorder_leaf_index"] == first_leaf + leaf
                raw = slice_bytes[leaf*32:(leaf+1)*32]
                assert row["lower"] == int.from_bytes(raw[:16], "little", signed=True)
                assert row["upper"] == int.from_bytes(raw[16:], "little", signed=True)
                assert row["upper"] >= 0
                x0, x1, y0, y1, z0, z1 = current
                outside = x1 < y0 or y1 < z0 or THETA < x0 + y0 + 3*z0
                if row["upper"] == 0:
                    assert outside
                    classification["outside_zero"] += 1
                else:
                    assert not outside
                    for axis, name in ((0, "x_width_id"), (1, "y_width_id")):
                        idx = row[name]
                        assert width_by_id[idx] == (current[axis*2], current[axis*2+1])
                        used_width_ids.add(idx)
                    classification[row["kind"]] += 1
                    if row["jensen_returned_value"] is not None:
                        classification["jensen_value"] += 1
                leaf += 1
            assert leaf == len(block["rows"]) == block["leaf_count"]
            assert pos - first_bit == block["bit_count"] == 2*leaf - 1
            assert block["last_preorder_leaf"] == first_leaf + leaf - 1
            assert sum(r["upper"] for r in block["rows"]) == block["upper_sum"]
            assert sum(r["lower"] for r in block["rows"]) == block["lower_sum"]

            tag = f"{leaf:04d}"
            data_module = MODULE_PREFIX + tag + "Data"
            check_module = MODULE_PREFIX + tag
            data = [
                "import ImbalancedChen.P2OriginalCompactQ80LeafUpperCertificate",
                "",
                "/-! Frozen candidate records for a complete actual F031 subtree.",
                "No numerical acceptance or endpoint claim is made by this data file. -/",
                f"namespace ImbalancedChen.{data_module}",
                "open P2OriginalCompactQ80EncloserSourceOnly",
                "",
                f"def rootCell : RawBox := {box_term(cell)}",
                f"def firstPreorderLeaf : ℕ := {first_leaf}",
                f"def candidateUpperSum : ℤ := {block['upper_sum']}",
                "",
                "def rows : List (RawBox × ℤ) := [",
            ]
            data += [f"  ({box_term(r['cell'])}, {r['upper']})" +
                     ("," if j+1 < leaf else "") for j, r in enumerate(block["rows"])]
            data += ["]", "", f"end ImbalancedChen.{data_module}", ""]
            data_bytes = "\n".join(data).encode()
            data_path = args.output / (data_module + ".lean")
            data_path.write_bytes(data_bytes)

            proof_tactic = "rfl" if leaf == 3 else "decide +kernel"
            check = f"""import ImbalancedChen.{data_module}
import ImbalancedChen.P2OriginalCompactQ80CertifiedReader
import ImbalancedChen.P2OriginalCompactQ80CertifiedWidth

/-! Uncompiled bounded F031 candidate. Run ordinary Lean, independent
leanchecker, and the two axiom reports before accepting this finite batch. -/
namespace ImbalancedChen.{check_module}

open P2OriginalCompactQ80LeafUpperCertificate
open P2OriginalCompactQ80CertifiedReader
open P2OriginalCompactQ80CertifiedWidth
open P2OriginalCompactQ80EncloserSourceOnly

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

abbrev rows := {data_module}.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  {proof_tactic}

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end ImbalancedChen.{check_module}

#print axioms ImbalancedChen.{check_module}.checked
#print axioms ImbalancedChen.{check_module}.source_upper_le
"""
            check_bytes = check.encode()
            check_path = args.output / (check_module + ".lean")
            check_path.write_bytes(check_bytes)
            report["blocks"].append({
                "id": block["id"], "leaf_count": leaf,
                "root_index": block["root_index"], "root_path": block["path"],
                "first_bit": first_bit, "bit_count": pos-first_bit,
                "first_preorder_leaf": first_leaf,
                "last_preorder_leaf": first_leaf+leaf-1,
                "candidate_upper_sum": block["upper_sum"],
                "classification": dict(classification),
                "unique_width_ids": sorted(used_width_ids),
                "bounds_slice_uncompressed_sha256": sha(slice_bytes),
                "data_file": data_path.name, "data_sha256": sha(data_bytes),
                "checker_file": check_path.name, "checker_sha256": sha(check_bytes),
            })

    report["generator_sha256"] = sha(Path(__file__).read_bytes())
    output_manifest = args.output / "leaf_benchmark_manifest.json"
    output_manifest.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"manifest": str(output_manifest),
                      "manifest_sha256": sha(output_manifest.read_bytes()),
                      "blocks": [{"id": b["id"], "leaves": b["leaf_count"],
                                  "classes": b["classification"],
                                  "data": b["data_file"], "checker": b["checker_file"]}
                                 for b in report["blocks"]]}, indent=2))


if __name__ == "__main__":
    main()
