"""Exact computational cross-check of fourth-wire Q80 prefix sums."""
import argparse
import hashlib
import importlib.util
import json
import math
from fractions import Fraction
from pathlib import Path
import re
import subprocess
import sys

import numpy as np


def sha_bytes(value):
    return hashlib.sha256(value).hexdigest()


def sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def replay(repo, commit, originals, wire, start, count):
    def fromgit(path):
        return subprocess.check_output(["git", "-C", str(repo), "show", f"{commit}:{path}"])

    manifest = json.loads(fromgit("proof-continuation-data/fourth-original/source-manifest.json"))
    metadata = fromgit("ImbalancedChen/P1OriginalFourthRawTableMetadata.lean")
    orig = originals / "certify_fourth_prefix_stronger.py"
    tablefile = originals / "fourth-prefix-stronger-derivative-table.json"
    hashes = {"source": sha(orig), "wire": sha(wire), "metadata": sha_bytes(metadata),
              "table_source": sha(tablefile)}
    assert hashes["source"] == manifest["sources"][orig.name]["sha256"]
    assert hashes["wire"] == manifest["wire"]["sha256"]
    assert hashes["metadata"] == manifest["metadata_lean"]["sha256"]
    assert hashes["table_source"] == manifest["sources"][tablefile.name]["sha256"]

    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("f037_frozen", orig)
    frozen = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(frozen)
    rawtable = json.loads(tablefile.read_bytes())
    tabletext = re.search(rb"def derivativeLowerUnits : List Nat\s*:=\s*\[([0-9,\s]+)\]", metadata)
    leantable = [int(x) for x in tabletext[1].split(b",") if x.strip()]
    table = frozen.derivative_table()
    assert len(table) == 8193
    assert leantable == table == list(map(int, rawtable["N_lower_units"]))

    with wire.open("rb") as source:
        source.seek(start * 17)
        prefix = source.read(count * 17)
    assert len(prefix) == count*17
    dtype = np.dtype([("lo", "<u2", (4,)), ("hi", "<u2", (4,)), ("winner", "u1")])
    data = np.frombuffer(prefix, dtype=dtype)
    checked = [None] * len(data)
    for mask in sorted(set(map(int, data["winner"]))):
        selected = np.flatnonzero(data["winner"] == mask)
        delta, r0, r1, *_ = frozen.geometry(
            data["lo"][selected].astype("int64"), data["hi"][selected].astype("int64"), mask
        )
        for t, i in enumerate(selected):
            lo, hi = (list(map(int, data[field][i])) for field in ("lo", "hi"))
            d, a, b = int(delta[t]), int(r0[t]), int(r1[t])
            endpoints = [(4 - k) * a + k * b for k in range(5)]
            widths = [y - x for x, y in zip(lo, hi)]
            hi_product = math.prod(hi)
            numerator = 16 * frozen.D * math.prod(widths) * d
            volume = math.prod(Fraction(x, frozen.N) for x in widths)
            product = math.prod(Fraction(x, frozen.N) for x in hi)
            indices = []
            floors = []
            for k in range(4):
                q_a, q_b = (Fraction(endpoints[j], 4 * frozen.D) for j in (k, k + 1))
                den_s = 128 * lo[3]
                ix = max(0, (4096 * (endpoints[k + 1] - 3 * den_s) + den_s - 1) // den_s)
                assert ix == max(0, math.ceil(4096 * (q_b / Fraction(lo[3], frozen.N) - 3)))
                floor_int = numerator * table[ix] // (hi_product * endpoints[k] * endpoints[k + 1])
                floor_rat = math.floor((volume * Fraction(d, frozen.D) / product) * table[ix] / (q_a * q_b))
                assert floor_int == floor_rat
                indices.append(ix)
                floors.append(str(floor_int))
            checked[i] = {
                "lo": lo, "hi": hi, "mask": mask, "average_units": d, "residual_units": [a, b],
                "indices": indices, "floors": floors, "row_q80": str(sum(map(int, floors))),
            }

    receipts = []
    for n in sorted({n for n in (64, 128, 512, 1500, count) if n <= count}):
        rows = checked[:n]
        sums = [row["row_q80"] for row in rows]
        receipts.append({
            "n": n, "sum": str(sum(map(int, sums))), "wire_prefix_sha256": sha_bytes(prefix[:17 * n]),
            "row_units_sha256": sha_bytes(("\n".join(sums) + "\n").encode()),
        })
    return {"commit": commit, "evidence": "COMPUTATIONAL_CROSS_CHECK_ONLY", **hashes,
            "q80_table_entries": len(table), "archive_start": start, "count": count,
            "wire_range_sha256": sha_bytes(prefix), "prefixes": receipts, "first_rows": checked}


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("repo", type=Path)
    p.add_argument("commit")
    p.add_argument("originals", type=Path)
    p.add_argument("wire", type=Path)
    p.add_argument("--start", type=int, required=True)
    p.add_argument("--count", type=int, required=True)
    args = p.parse_args()
    print(json.dumps(replay(args.repo, args.commit, args.originals, args.wire, args.start, args.count), separators=(",",":")))
