"""Reconstruct the complete original source forest from observation streams.

This is candidate-data integrity checking, not Lean kernel verification.
Every original split and every terminal record must be consumed exactly once.
"""
import argparse
import gzip
import hashlib
import json
import resource
import struct
import time
from pathlib import Path
import certify_extended_prefix as original

CELL = struct.Struct("<6Q")
EXPECTED_UPPER = 144590669409566793572719
EXPECTED_LOWER = 131895333593769925141550


def sha256(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


class Bits:
    def __init__(self, file):
        self.file, self.word, self.used, self.count = file, 0, 0, 0
        self.hash = hashlib.sha256()

    def write(self, bit):
        self.word |= bit << self.used
        self.used += 1
        self.count += 1
        if self.used == 8:
            self.flush()

    def flush(self):
        if self.used:
            data = bytes([self.word])
            self.file.write(data)
            self.hash.update(data)
            self.word, self.used = 0, 0


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path)
    args = ap.parse_args()
    root = args.directory
    receipt = json.loads((root / "export_receipt.json").read_text())
    for name, record in receipt["files"].items():
        assert sha256(root / name) == record["sha256"], name
    start = time.monotonic()
    splits = set()
    split_hash = hashlib.sha256()
    with gzip.open(root / "split_cells.u64le.gz", "rb") as f:
        while data := f.read(48):
            assert len(data) == 48
            assert data not in splits, "duplicate split"
            splits.add(data)
            split_hash.update(data)
    assert split_hash.hexdigest() == receipt["uncompressed_sha256"]["splits"]
    terminals = {}
    leaf_hash = hashlib.sha256()
    with gzip.open(root / "terminal_leaves.i128le.gz", "rb") as f:
        while data := f.read(80):
            assert len(data) == 80
            key = data[:48]
            assert key not in terminals, "duplicate terminal"
            assert key not in splits, "cell simultaneously split and terminal"
            terminals[key] = data[48:]
            leaf_hash.update(data)
    assert leaf_hash.hexdigest() == receipt["uncompressed_sha256"]["leaves"]
    counts = {"splits": 0, "leaves": 0, "zero_upper_leaves": 0, "exact_nonzero_leaves": 0}
    sums = {"lower": 0, "upper": 0}
    records = []
    max_depth = 0
    ordered_hash = hashlib.sha256()
    node_log = []
    with (root / "forest_preorder.bits").open("wb") as tree_file, gzip.open(
        root / "forest_leaf_bounds.i128le.gz", "wb", compresslevel=1
    ) as bounds_file:
        bits = Bits(tree_file)
        for root_index, cell in enumerate(original.initial_cells()):
            initial_bits, initial_leaves = bits.count, counts["leaves"]
            initial_lower, initial_upper = sums["lower"], sums["upper"]
            stack = [(cell, 0)]
            while stack:
                c, depth = stack.pop()
                max_depth = max(max_depth, depth)
                key = CELL.pack(*c)
                if key in splits:
                    splits.remove(key)
                    counts["splits"] += 1
                    bits.write(1)
                    axis = 0
                    for candidate in (1, 2):
                        if (c[2*candidate+1]-c[2*candidate])*c[2*axis] > (c[2*axis+1]-c[2*axis])*c[2*candidate]:
                            axis = candidate
                    j = 2*axis
                    midpoint = (c[j]+c[j+1])//2
                    assert c[j] < midpoint < c[j+1]
                    left, right = list(c), list(c)
                    left[j+1] = midpoint
                    right[j] = midpoint
                    stack.append((tuple(right), depth+1))
                    stack.append((tuple(left), depth+1))
                else:
                    data = terminals.pop(key)
                    lo, hi = (int.from_bytes(data[i:i+16], "little", signed=True) for i in (0, 16))
                    assert 0 <= lo <= hi
                    bits.write(0)
                    bounds_file.write(data)
                    ordered_hash.update(data)
                    counts["leaves"] += 1
                    counts["zero_upper_leaves"] += hi == 0
                    counts["exact_nonzero_leaves"] += hi == lo and hi != 0
                    sums["lower"] += lo
                    sums["upper"] += hi
                    if hi and len(node_log) < 16:
                        node_log.append({"root": root_index, "cell": c, "lower": lo, "upper": hi})
            records.append({"root": root_index, "cell": cell, "first_bit": initial_bits,
                "bit_count": bits.count-initial_bits, "first_leaf": initial_leaves,
                "leaf_count": counts["leaves"]-initial_leaves,
                "lower_sum": sums["lower"]-initial_lower, "upper_sum": sums["upper"]-initial_upper})
        bits.flush()
    assert not splits, "unreachable split records"
    assert not terminals, "unreachable terminal records"
    assert counts["splits"] == receipt["counts"]["splits"]
    assert counts["leaves"] == 21 + counts["splits"]
    assert sums == receipt["totals"]
    if receipt["archive_fields_match"]:
        assert counts["splits"] == 2000000
        assert counts["leaves"] == 2000021
        assert sums == {"lower": EXPECTED_LOWER, "upper": EXPECTED_UPPER}
    result = {
        "status": "COMPLETE_CANDIDATE_SOURCE_FOREST_NOT_LEAN_VERIFIED",
        "source_commit": receipt["producer_commit"],
        "producer_sha256": receipt["producer_sha256"],
        "exporter_sha256": receipt["exporter_sha256"],
        "reconstructor_sha256": sha256(Path(__file__)),
        "input_export_receipt_sha256": sha256(root / "export_receipt.json"),
        "counts": counts, "totals": sums, "max_depth": max_depth,
        "topology_encoding": "LSB-first preorder: 1 splits by original relative-width axis and exact integer midpoint; 0 is terminal; 21 frozen roots in original order",
        "topology_bits": bits.count, "topology_sha256": bits.hash.hexdigest(),
        "bounds_encoding": "preorder leaf lower then upper; two signed 128-bit little-endian integers",
        "bounds_uncompressed_sha256": ordered_hash.hexdigest(),
        "bounds_compressed_sha256": sha256(root / "forest_leaf_bounds.i128le.gz"),
        "roots": records,
        "seconds": time.monotonic()-start,
        "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "lean_coverage": 0,
        "remaining_proof": "Bind topology and every upper bound to existing SourceForest and source Q80 interpreter, then apply forest_integral_enclosure.",
    }
    (root / "forest_receipt.json").write_text(json.dumps(result, indent=2)+"\n")
    (root / "preorder_nonzero_sample.json").write_text(json.dumps(node_log, indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k != "roots"}, indent=2))


if __name__ == "__main__":
    main()
