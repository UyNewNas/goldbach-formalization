"""Generate checked, resumable Q80 leaves for an exact manifest 58 range."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import tempfile


RECORD = struct.Struct("<4H4HB")
START = 870000
COUNT = 15000
WIRE_SHA = "561f5dc9ff2f6d64ba739de830511f6f68bf1f7be0c724655a8435c7edb914da"
TABLE_SHA = "b9fb8fdd3cdcb8ae89d00e561cb9a8ddcc5683365de773df7c36bbf31c406d36"
SEGMENT_SHA = "55a4f2726e4d942c05c49a4d6cb37c785750fb80055103df4b77ee9f99f69c33"
MODULE_PREFIX = "P1OriginalFourthManifest58Q80"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_exact(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError(f"refusing to overwrite a different generated file {path}")
        return
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".q80-", delete=False) as stream:
        stream.write(data)
        pending = Path(stream.name)
    pending.replace(path)


def leaf_source(begin, rows, derivative):
    keys = sorted({x for row in rows for x in row["indices"]})
    if not all(0 <= j < len(derivative) for j in keys):
        raise ValueError("invalid exact index candidate")
    pairs = [f"({i}, {derivative[i]})" for i in keys]
    requests = ",\n".join("  " + ", ".join(pairs[i:i + 4]) for i in range(0, len(pairs), 4))
    end = begin + len(rows)
    name = f"{MODULE_PREFIX}Leaf{begin}_{end}"
    theorem = f"units_{begin}_{end}"
    result = sum(int(w["row_q80"]) for w in rows)
    defs = []
    for i, row in enumerate(rows):
        lo = ", ".join(str(j) for j in row["lo"])
        hi = ", ".join(str(j) for j in row["hi"])
        defs.append(f"""private def r{i} : FourthWireRow := ⟨![{lo}], ![{hi}], {row["mask"]}⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q{i} : packedUnits r{i} = {row["row_q80"]} :=
  rowCheck_sound requests requests_checked r{i} (by decide +kernel)""")
    row_defs = "\n\n".join(defs)
    list_rows = ", ".join(f"r{i}" for i in range(len(rows)))
    proofs = ", ".join(f"q{i}" for i in range(len(rows)))
    text = f"""import ImbalancedChen.P1OriginalFourthQ80ArchiveRanges

/-!
The indexed source bytes check the exact packed row literals. One verified
sparse table supplies every derivative index used by these row checks.
-/
namespace ImbalancedChen.P1OriginalFourthManifest58Q80

open P1OriginalFourthIndexedArchive (archiveBlockBytesIndexed)
open P1OriginalFourthPackedTable (FourthWireRow)
open P1OriginalFourthPackedArithmeticSoundness (encodeRows)
open P1OriginalFourthPackedTable.Metadata (derivativeLowerUnits)
open P1OriginalFourthQ80SparseLookup (checkSparse)
open P1OriginalFourthQ80ArchiveRanges

private def requests : List (ℕ × ℕ) := [
{requests} ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

{row_defs}

private def archivedRows : List FourthWireRow := [{list_rows}]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem indexedBytes_eq : encodeRows archivedRows = archiveBlockBytesIndexed {begin} {len(rows)} := by
  decide +kernel

theorem {theorem} : unitsAt {begin} {len(rows)} = {result} := by
  apply unitsAt_eq_of_encode {begin} {len(rows)} archivedRows indexedBytes_eq
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    {proofs}]
  norm_num

end ImbalancedChen.P1OriginalFourthManifest58Q80
"""
    return {
        "module": name, "theorem": theorem, "start": begin, "stop": end,
        "units": str(result), "entries": len(keys), "source_sha256": sha(text.encode()),
    }, text


def join_source(parts, final):
    if any(a["stop"] != b["start"] for a, b in zip(parts, parts[1:])):
        raise ValueError("noncontiguous range assembly")
    begin = parts[0]["start"]
    end = parts[-1]["stop"]
    n = end - begin
    result = sum(int(p["units"]) for p in parts)
    name = f"{MODULE_PREFIX}{'Assemble' if final else 'Join'}{begin}_{end}"
    theorem = f"assembled_units_{begin}_{end}" if final else f"joined_units_{begin}_{end}"
    imports = "\n".join(f"import ImbalancedChen.{p['module']}" for p in parts)
    extra_import = "\nimport ImbalancedChen.P1OriginalFourthManifest58Q80Range" if final else ""
    joined = []
    last = parts[0]["theorem"]
    for i, item in enumerate(parts[1:], start=1):
        nxt = f"h{i}"
        joined.append(f"  have {nxt} := join_units {last} {item['theorem']}")
        last = nxt
    if joined:
        proof = "\n".join(joined) + f"\n  norm_num at {last}\n  exact {last}"
    else:
        proof = f"  exact {last}"
    extra_theorem = ""
    if final:
        extra_theorem = f"""
theorem range_gain_{begin}_{end} :
    ({result} : ℝ) / 2^80 ≤ integralAt {begin} {n} := by
  exact P1OriginalFourthManifest58Q80Range.manifest58_subrange_exact_gain_le
    (offset := {begin - START}) (by decide) {theorem}
"""
    text = f"""{imports}{extra_import}

namespace ImbalancedChen.P1OriginalFourthManifest58Q80

open P1OriginalFourthQ80ArchiveRanges

attribute [local irreducible] unitsAt

theorem {theorem} : unitsAt {begin} {n} = {result} := by
{proof}
{extra_theorem}
end ImbalancedChen.P1OriginalFourthManifest58Q80
"""
    return {
        "module": name, "theorem": f"range_gain_{begin}_{end}" if final else theorem,
        "start": begin, "stop": end, "units": str(result), "source_sha256": sha(text.encode()),
        "imports": [p["module"] for p in parts],
    }, text


def generate(args):
    dataset = json.loads(args.replay.read_bytes())
    if dataset["archive_start"] != START or dataset["count"] != COUNT:
        raise ValueError("expected numeric candidates for original manifest segment 58")
    if not 0 <= args.offset < COUNT or not 1 <= args.count <= COUNT - args.offset:
        raise ValueError("requested range is outside manifest 58")
    if not 1 <= args.leaf_size <= 128 or not 2 <= args.fanout <= 32:
        raise ValueError("expected a bounded leaf size and join fanout")
    original_table = args.table.read_bytes()
    if sha(original_table) != TABLE_SHA or dataset["table_source"] != TABLE_SHA:
        raise ValueError("unexpected original derivative table")
    with args.wire.open("rb") as src:
        if hashlib.file_digest(src, "sha256").hexdigest() != WIRE_SHA or dataset["wire"] != WIRE_SHA:
            raise ValueError("unexpected original archive")
        src.seek(START * RECORD.size)
        raw = src.read(COUNT * RECORD.size)
    if sha(raw) != SEGMENT_SHA or dataset["wire_range_sha256"] != SEGMENT_SHA:
        raise ValueError("manifest 58 segment fingerprint differs")
    table = list(map(int, json.loads(original_table)["N_lower_units"]))
    rows = dataset["first_rows"]
    if len(table) != 8193 or len(rows) != COUNT:
        raise ValueError("unexpected data size")
    stop = args.offset + args.count
    args.out.mkdir(exist_ok=True, parents=True)
    leaves = []
    for i in range(args.offset, stop, args.leaf_size):
        j = min(stop, i + args.leaf_size)
        for k in range(i, j):
            row = rows[k]
            if tuple(row["lo"] + row["hi"] + [row["mask"]]) != RECORD.unpack_from(raw, k * RECORD.size):
                raise ValueError(f"row {START + k} differs from its original archive bytes")
        info, source = leaf_source(START + i, rows[i:j], table)
        info["wire_sha256"] = sha(raw[i*RECORD.size:j*RECORD.size])
        write_exact(args.out / (info["module"] + ".lean"), source.encode())
        leaves.append(info)
    joins = []
    parts = leaves
    while len(parts) > args.fanout:
        wave = []
        for b in range(0, len(parts), args.fanout):
            batch = parts[b:b + args.fanout]
            if len(batch) == 1:
                wave.append(batch[0])
                continue
            info, source = join_source(batch, final=False)
            write_exact(args.out / (info["module"] + ".lean"), source.encode())
            wave.append(info)
        joins.append(wave)
        parts = wave
    final, source = join_source(parts, final=True)
    write_exact(args.out / (final["module"] + ".lean"), source.encode())
    manifest = {
        "archive_sha256": WIRE_SHA, "segment58_sha256": SEGMENT_SHA, "derivative_table_sha256": TABLE_SHA,
        "start": START + args.offset, "stop": START + stop,
        "leaves": leaves, "joins": joins, "assembly": final,
    }
    write_exact(args.out / "manifest.json", (json.dumps(manifest, indent=2) + "\n").encode())
    print(json.dumps({"leaves": len(leaves), "waves": len(joins), "assembly": final}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("replay", type=Path)
    parser.add_argument("wire", type=Path)
    parser.add_argument("table", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--offset", type=int, default=0)
    parser.add_argument("--count", type=int, required=True)
    parser.add_argument("--leaf-size", type=int, default=64)
    parser.add_argument("--fanout", type=int, default=16)
    generate(parser.parse_args())
