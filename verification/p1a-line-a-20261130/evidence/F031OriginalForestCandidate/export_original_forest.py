"""Export candidate original Q80 source forest; this is not a Lean certificate.

The immutable producer is executed with observation-only hooks. The enclosure,
heap order, serials, stopping condition and arithmetic source are unchanged.
All exact/empty terminal leaves are retained alongside the final active heap.
"""
import argparse
import gzip
import hashlib
import json
import resource
import struct
import sys
import time
from pathlib import Path

PRODUCER_SHA256 = "1b77aa5deb90e0f39e06c776847a7e9fff27e23d584036955741b015ca05ad29"
ARITHMETIC_SHA256 = "67b9429667e18786058e0fe58676fbe09d556868468f1281166cac2b55f8604e"
ROOT = Path(__file__).resolve().parent


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--max-splits", type=int, default=2000000)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    producer = ROOT / "certify_extended_prefix.py"
    arithmetic = ROOT / "certify_conservative_chen.py"
    for p, expected in [(producer, PRODUCER_SHA256), (arithmetic, ARITHMETIC_SHA256)]:
        actual = hashlib.sha256(p.read_bytes()).hexdigest()
        if actual != expected:
            raise RuntimeError(f"immutable source mismatch: {p.name}: {actual}")
    source = producer.read_text()
    start = time.monotonic()
    counts = {"splits": 0, "exact_leaves": 0, "active_leaves": 0}
    totals = {"lower": 0, "upper": 0}
    hashes = {k: hashlib.sha256() for k in ("splits", "leaves", "nodes")}
    sample = []
    split_file = gzip.open(args.out / "split_cells.u64le.gz", "wb", compresslevel=1)
    leaf_file = gzip.open(args.out / "terminal_leaves.i128le.gz", "wb", compresslevel=1)

    def observe_split(cell):
        data = struct.pack("<6Q", *cell)
        split_file.write(data)
        hashes["splits"].update(data)
        counts["splits"] += 1

    def observe_leaf(cell, lo, hi, active):
        assert 0 <= lo <= hi < 2**127
        data = struct.pack("<6Q", *cell) + lo.to_bytes(16, "little", signed=True) + hi.to_bytes(16, "little", signed=True)
        leaf_file.write(data)
        hashes["leaves"].update(data)
        counts["active_leaves" if active else "exact_leaves"] += 1
        totals["lower"] += lo
        totals["upper"] += hi
        if len(sample) < 32:
            sample.append({"cell": cell, "lower": lo, "upper": hi, "active": active})

    def observe_table(table):
        with gzip.open(args.out / "nodes.i128le.gz", "wb", compresslevel=1) as f:
            for row in zip(table.ll, table.lh, table.hl, table.hh):
                data = b"".join(v.to_bytes(16, "little", signed=True) for v in row)
                f.write(data)
                hashes["nodes"].update(data)

    def observe_finish(heap, total_lo, total_hi):
        # Previously emitted exact leaves never re-enter the active heap.
        for _, _, cell, lo, hi in heap:
            observe_leaf(cell, lo, hi, True)
        assert totals == {"lower": total_lo, "upper": total_hi}
        assert counts["exact_leaves"] + counts["active_leaves"] == 21 + counts["splits"]
        split_file.close()
        leaf_file.close()
        (args.out / "sample_leaves.json").write_text(json.dumps(sample, indent=2) + "\n")

    replacements = [
        ("    first_lo,first_hi=first_integral(args.first_terms)",
         "    observe_table(table)\n    first_lo,first_hi=first_integral(args.first_terms)"),
        ("        total_lo+=lo;total_hi+=hi\n        if hi>lo:",
         "        total_lo+=lo;total_hi+=hi\n        if hi == lo:\n            observe_leaf(cell, lo, hi, False)\n        if hi>lo:"),
        ("        assert cell[j]<mid<cell[j+1]",
         "        assert cell[j]<mid<cell[j+1]\n        observe_split(cell)"),
        ("            total_lo+=cl;total_hi+=ch\n            if ch>cl:",
         "            total_lo+=cl;total_hi+=ch\n            if ch == cl:\n                observe_leaf(child, cl, ch, False)\n            if ch>cl:"),
        ("    upper=fixed_hi+F(total_hi,Q)",
         "    observe_finish(heap, total_lo, total_hi)\n    upper=fixed_hi+F(total_hi,Q)"),
    ]
    for old, new in replacements:
        if source.count(old) != 1:
            raise RuntimeError("observation hook location was not unique")
        source = source.replace(old, new)
    namespace = {
        "__name__": "__main__", "__file__": str(producer),
        "observe_table": observe_table, "observe_leaf": observe_leaf,
        "observe_split": observe_split, "observe_finish": observe_finish,
    }
    sys.argv = [str(producer), "--target", "6809/1000", "--max-splits", str(args.max_splits),
                "--table-mesh", "16384", "--table-maximum", "12", "--first-terms", "20",
                "--report-every", "50000", "--output", str(args.out / "aggregate.json")]
    try:
        exec(compile(source, str(producer), "exec"), namespace)
    finally:
        split_file.close()
        leaf_file.close()
    aggregate = json.loads((args.out / "aggregate.json").read_text())
    frozen = json.loads((ROOT / "frozen_aggregate.json").read_text())
    differences = {}
    if args.max_splits == 2000000:
        for key, value in frozen.items():
            if key != "seconds" and aggregate[key] != value:
                differences[key] = {"expected": value, "actual": aggregate[key]}
        if differences:
            raise RuntimeError(f"archived aggregate differs: {differences}")
    receipt = {
        "status": "CANDIDATE_DATA_ONLY_NOT_LEAN_VERIFIED",
        "manuscript_repository": "UyNewNas/chen-imbalanced-semiprimes",
        "producer_commit": "ba6ec11d800eccc54406490631895e174de85766",
        "producer_sha256": PRODUCER_SHA256, "arithmetic_sha256": ARITHMETIC_SHA256,
        "exporter_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "instrumented_source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "counts": counts, "totals": totals,
        "uncompressed_sha256": {k: h.hexdigest() for k, h in hashes.items()},
        "files": {p.name: {"bytes": p.stat().st_size, "sha256": hashlib.sha256(p.read_bytes()).hexdigest()}
                  for p in sorted(args.out.glob("*.gz"))},
        "archive_fields_match": args.max_splits == 2000000 and not differences,
        "seconds": time.monotonic() - start,
        "peak_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "remaining_proof": "Lean-check full source topology and actual Q80 leaf arithmetic, then aggregate into forest_integral_enclosure.",
    }
    (args.out / "export_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2), flush=True)


if __name__ == "__main__":
    main()
