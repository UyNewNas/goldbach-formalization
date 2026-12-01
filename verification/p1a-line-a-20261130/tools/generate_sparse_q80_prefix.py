"""Generate resumable Lean Q80 archive blocks from untrusted replay data."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import tempfile


ARCHIVE_RECORD = struct.Struct("<4H4HB")
WIRE_SHA = "561f5dc9ff2f6d64ba739de830511f6f68bf1f7be0c724655a8435c7edb914da"
TABLE_SHA = "b9fb8fdd3cdcb8ae89d00e561cb9a8ddcc5683365de773df7c36bbf31c406d36"


def hash_bytes(data):
    return hashlib.sha256(data).hexdigest()


def row_source(index, row, paired):
    lo = ", ".join(str(n) for n in row["lo"])
    hi = ", ".join(str(n) for n in row["hi"])
    paired_rewrite = (
        f"  rw [← rowUnitsIntPaired_eq (sparseLookup requests) (toCommonRow r{index})]\n" if paired else ""
    )
    return f"""private def r{index} : FourthWireRow := ⟨![{lo}], ![{hi}], {row["mask"]}⟩

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem q{index} : packedRowUnitsInt r{index} = {row["row_q80"]} := by
  have hidx : ∀ k : Fin 4, rowMeshIndex (toCommonRow r{index}) k ∈ requests.map Prod.fst := by
    decide +kernel
  unfold packedRowUnitsInt
  rw [← rowUnitsInt_sparse_eq requests requests_checked (toCommonRow r{index}) hidx]
{paired_rewrite}  decide +kernel
"""


def block_source(name, begin, rows, table, indexed, paired):
    keys = sorted({j for row in rows for j in row["indices"]})
    pairs = [f"({j}, {table[j]})" for j in keys]
    entries = ",\n".join("  " + ", ".join(pairs[i:i + 4]) for i in range(0, len(pairs), 4))
    indices = range(begin, begin + len(rows))
    row_definitions = "\n".join(row_source(i, r, paired) for i, r in zip(indices, rows))
    named_rows = ", ".join(f"r{i}" for i in indices)
    named_facts = ", ".join(f"q{i}" for i in indices)
    result = sum(int(r["row_q80"]) for r in rows)
    arch = "IndexedArchive" if indexed else "ManifestSegments"
    seek = "archiveBlockBytesIndexed" if indexed else "archiveBlockBytes"
    decode = "decode_archiveBlockIndexed" if indexed else "decode_archiveBlock"
    paired_import = "import ImbalancedChen.P1OriginalFourthQ80PairedCorners\n" if paired else ""
    paired_open = "open P1OriginalFourthQ80PairedCorners (rowUnitsIntPaired_eq)\n" if paired else ""
    lookup_extra = " sparseLookup" if paired else ""
    return f"""import ImbalancedChen.P1OriginalFourthQ80SparseLookup
import ImbalancedChen.P1OriginalFourthRowQ80PrefixLeaves
import ImbalancedChen.P1OriginalFourth{arch}
{paired_import}
/-!
The checked sparse lookup is reused by all rows in this byte-bound block.
-/
namespace ImbalancedChen.P1OriginalFourthQ80PrefixBlocks

open P1OriginalFourthArchiveWireSource (originalFourthWireRows)
open P1OriginalFourth{arch} ({seek} {decode})
open P1OriginalFourthPackedTable (FourthWireRow)
open P1OriginalFourthPackedTable.Metadata (derivativeLowerUnits)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow encodeRows decodeWireRows_encodeRows)
open P1OriginalFourthRowQ80Integer (rowMeshIndex)
open P1OriginalFourthRowQ80PrefixLeaves (packedRowUnitsInt)
open P1OriginalFourthQ80SparseLookup (checkSparse rowUnitsInt_sparse_eq{lookup_extra})
{paired_open}
private def requests : List (ℕ × ℕ) := [
{entries} ]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem requests_checked : checkSparse 0 derivativeLowerUnits requests = true := by
  decide +kernel

{row_definitions}
private def archivedRows : List FourthWireRow := [{named_rows}]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem archiveBytes_eq : encodeRows archivedRows = {seek} {begin} {len(rows)} := by
  decide +kernel

private theorem archiveRows_eq : archivedRows = (originalFourthWireRows.drop {begin}).take {len(rows)} := by
  have h := {decode} {begin} {len(rows)}
  rw [← archiveBytes_eq, decodeWireRows_encodeRows] at h
  exact Option.some.inj h

theorem {name} :
    (((originalFourthWireRows.drop {begin}).take {len(rows)}).map packedRowUnitsInt).sum = {result} := by
  rw [← archiveRows_eq]
  simp only [archivedRows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    {named_facts}]
  norm_num

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
""", len(keys), result


def aggregate_source(blocks, n, total):
    imports = "\n".join(f'import ImbalancedChen.{b["module"]}' for b in blocks)
    glue = []
    pred = "original_first64_units"
    for i, item in enumerate(blocks):
        name = f"h{i}"
        glue.append(f'  have {name} := joinBlock {pred} {item["theorem"]}')
        pred = name
    glue_text = "\n".join(glue)
    return f"""{imports}
import ImbalancedChen.P1OriginalFourthQ80Prefix64

/-!
The certified ordered prefix gives a lower bound on the sum of its exact
limiting integrals.
-/
namespace ImbalancedChen.P1OriginalFourthQ80PrefixBlocks

open P1OriginalFourthArchiveWireSource (originalFourthWireRows)
open P1OriginalFourthPackedArithmeticSoundness (toCommonRow)
open P1OriginalFourthRowQ80Integral (limitingRowIntegral)
open P1OriginalFourthPrefixRowGain (original_prefix_floor_sum_le)
open P1OriginalFourthRowQ80PrefixLeaves (packedRowUnitsInt checked_prefix_units_eq)
open P1OriginalFourthQ80Prefix64 (original_first64_units)

private theorem joinBlock {{begin count : ℕ}} {{x y : ℤ}}
    (hpre : ((originalFourthWireRows.take begin).map packedRowUnitsInt).sum = x)
    (hnext : (((originalFourthWireRows.drop begin).take count).map packedRowUnitsInt).sum = y) :
    ((originalFourthWireRows.take (begin + count)).map packedRowUnitsInt).sum = x + y := by
  rw [List.take_add, List.map_append, List.sum_append, hpre, hnext]

theorem original_first{n}_units :
    ((originalFourthWireRows.take {n}).map packedRowUnitsInt).sum = {total} := by
{glue_text}
  norm_num at {pred}
  simpa only [List.map_take] using {pred}

theorem original_first{n}_gain_le :
    ({total} : ℝ) / 2^80 ≤
      ((originalFourthWireRows.take {n}).map
        (fun r => limitingRowIntegral (toCommonRow r))).sum := by
  have hn : {n} ≤ (1500 : ℕ) := by decide
  have h := original_prefix_floor_sum_le hn
  rw [← checked_prefix_units_eq hn, original_first{n}_units] at h
  exact h

end ImbalancedChen.P1OriginalFourthQ80PrefixBlocks
"""


def write_exact(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError(f"refusing to overwrite a different generated file {path}")
        return
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".q80-", delete=False) as stream:
        stream.write(data)
        pending = Path(stream.name)
    pending.replace(path)


def generate(args):
    replay = json.loads(args.replay.read_bytes())
    rows = replay["first_rows"]
    if not 64 < args.stop <= len(rows) <= 1500 or not 1 <= args.block_size <= 128:
        raise ValueError("expected end inside the already admitted prefix and a bounded block size")
    if args.paired_from is not None and (not 64 <= args.paired_from <= args.stop or
                                         (args.paired_from - 64) % args.block_size != 0):
        raise ValueError("paired-from must name a generated block boundary")
    table_blob = args.table.read_bytes()
    if hash_bytes(table_blob) != TABLE_SHA or replay["table_source"] != TABLE_SHA:
        raise ValueError("unexpected original derivative table")
    with args.wire.open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != WIRE_SHA or replay["wire"] != WIRE_SHA:
            raise ValueError("unexpected original archive")
        f.seek(0)
        raw = f.read(ARCHIVE_RECORD.size * args.stop)
    table = list(map(int, json.loads(table_blob)["N_lower_units"]))
    if len(table) != 8193:
        raise ValueError("unexpected derivative table size")
    for i, row in enumerate(rows[:args.stop]):
        rec = ARCHIVE_RECORD.unpack_from(raw, ARCHIVE_RECORD.size * i)
        if tuple(row["lo"] + row["hi"] + [row["mask"]]) != rec:
            raise ValueError(f"row {i} differs from the original archive")
    args.out.mkdir(exist_ok=True, parents=True)
    blocks = []
    for at in range(64, args.stop, args.block_size):
        until = min(at + args.block_size, args.stop)
        name = f"P1OriginalFourthQ80PrefixBlock{at:04d}_{until:04d}"
        theorem = f"block_units_{at}_{until}"
        paired = args.paired_from is not None and at >= args.paired_from
        source, key_count, units = block_source(theorem, at, rows[at:until], table, args.indexed, paired)
        write_exact(args.out / (name + ".lean"), source.encode())
        blocks.append({
            "module": name, "theorem": theorem, "start": at, "stop": until,
            "entries": key_count, "units": str(units), "source_sha256": hash_bytes(source.encode()),
            "wire_sha256": hash_bytes(raw[ARCHIVE_RECORD.size * at:ARCHIVE_RECORD.size * until])
        })
    total = sum(int(r["row_q80"]) for r in rows[:args.stop])
    agg = f"P1OriginalFourthQ80Prefix{args.stop}Blocks"
    source = aggregate_source(blocks, args.stop, total)
    write_exact(args.out / (agg + ".lean"), source.encode())
    manifest = {
        "archive_sha256": WIRE_SHA, "original_table_sha256": TABLE_SHA,
        "assembly": agg, "assembly_sha256": hash_bytes(source.encode()),
        "archive_prefix_sha256": hash_bytes(raw), "total": str(total), "blocks": blocks
    }
    if args.paired_from is not None:
        manifest["paired_from"] = args.paired_from
    manifest_file = args.out / "manifest.json"
    if not manifest_file.exists() or json.loads(manifest_file.read_bytes()) != manifest:
        write_exact(manifest_file, (json.dumps(manifest, indent=2) + "\n").encode())
    print(json.dumps({"blocks": len(blocks), "stop": args.stop, "total": str(total)}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("replay", type=Path)
    parser.add_argument("wire", type=Path)
    parser.add_argument("table", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--stop", required=True, type=int)
    parser.add_argument("--block-size", default=64, type=int)
    parser.add_argument("--indexed", action="store_true")
    parser.add_argument("--paired-from", type=int)
    generate(parser.parse_args())
