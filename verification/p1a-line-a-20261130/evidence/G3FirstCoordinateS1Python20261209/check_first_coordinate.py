#!/usr/bin/env python3
"""G3 S1: check the ORIGINAL new fifth archive's first-coordinate bound only.
No integral floor or arithmetic mean is checked by this program.
Inputs: the exact frozen G3_FIXTURES.json and either the original staged
G3_INPUTS.zip or the original public numerical-evidence release ZIP.
"""
import argparse, ast, hashlib, io, json, struct, zipfile
from pathlib import Path

MANIFEST_SHA = "f79c794c614af8b4aec78ca4601f9b6e6d58f3e47d72b72eac98f94003cca184"
STAGE_SHA = "5903eadd154aa06797a22a2b01399c6255b25d67d688a283630c56ef33f0c328"
RELEASE_SHA = "8f1bdf63e1aa972256b2422f824f3d177617b31bf41b6a2b8cf29b0562647ad1"
RELEASE_PREFIX = "chen-numerical-evidence-20261010-renewal-v2/"
def require(ok, msg):
    if not ok:
        raise ValueError(msg)
def digest(data):
    return hashlib.sha256(data).hexdigest()
def file_digest(p):
    with open(p, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()
def check_cells(raw, expected_grid, count):
    require(raw[:8] == b"\x93NUMPY\x01\x00", "NPY version mismatch")
    header_len = struct.unpack_from("<H", raw, 8)[0]
    off = 10 + header_len
    require(off == 128, "original header length mismatch")
    h = ast.literal_eval(raw[10:off].decode("ascii"))
    require(h == {"descr":"<i8", "fortran_order":False, "shape":(count,10)}, "original dtype/shape mismatch")
    require(len(raw) == off + 80*count, "original byte length mismatch")
    max_lo = None
    for j, row in enumerate(struct.iter_unpack("<10q", raw[off:])):
        g, lo = row[:2]
        require(g == expected_grid and g > 0, f"wrong grid at {j}")
        require(lo >= 0 and 200*(lo+1) <= 39*g, f"first-coordinate bound failed at {j}")
        max_lo = lo if max_lo is None else max(lo,max_lo)
    return max_lo
def unique(z):
    names = z.namelist()
    require(len(names) == len(set(names)), "duplicate ZIP members")
def self_test():
    # These are synthetic tests, not original finite coverage.
    def npy(rows):
        header = repr({"descr":"<i8", "fortran_order":False, "shape":(len(rows),10)}).encode("ascii")
        header += b" "*(117-len(header))+b"\n"
        return b"\x93NUMPY\x01\x00"+struct.pack("<H",len(header))+header+b"".join(struct.pack("<10q",g,lo,*([0]*8)) for g,lo in rows)
    for g,k in [(400,77),(800,155)]:
        require(check_cells(npy([(g,k)]),g,1)==k,"boundary pass")
        require(check_cells(npy([]),g,0) is None,"empty pass")
        for row in [(g,k+1),(g,-1),(g+1,k)]:
            try: check_cells(npy([row]),g,1)
            except ValueError: pass
            else: raise ValueError("boundary rejection failed")
    print("PASS: 10 synthetic boundary cases; original rows checked = 0")
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--manifest",type=Path)
    ap.add_argument("--archive",type=Path)
    ap.add_argument("--self-test",action="store_true")
    a=ap.parse_args()
    if a.self_test:
        self_test()
        return
    require(a.manifest and a.archive, "supply --manifest and --archive")
    require(file_digest(a.manifest)==MANIFEST_SHA, "manifest identity mismatch")
    m=json.loads(a.manifest.read_text())
    sha=file_digest(a.archive)
    require(sha in (STAGE_SHA,RELEASE_SHA), "archive identity mismatch")
    expected={f"{k}{j:04d}" for k in "CF" for j in range(47)}
    blocks=m["blocks"]
    require(len(blocks)==94 and {b["block"] for b in blocks}==expected,"block coverage mismatch")
    results=[]
    with zipfile.ZipFile(a.archive) as z:
        unique(z)
        for b in blocks:
            key=b["block"]
            member=next(x for x in b["members"] if x["source_member"]=="cells.npy")
            if sha==STAGE_SHA:
                raw=z.read(member["staged"])
            else:
                npz=z.read(RELEASE_PREFIX+b["input_original"])
                require(digest(npz)==b["original_npz_sha256"],"NPZ identity mismatch "+key)
                with zipfile.ZipFile(io.BytesIO(npz)) as inner:
                    unique(inner)
                    raw=inner.read(member["source_member"])
            require(len(raw)==member["bytes"] and digest(raw)==member["sha256"],"cells identity mismatch "+key)
            g=400 if key.startswith("C") else 800
            k=check_cells(raw,g,b["source_count"])
            results.append({"block":key,"grid":g,"rows":b["source_count"],"max_lo_first":k,"cells_sha256":member["sha256"]})
    c=sum(x["rows"] for x in results if x["grid"]==400)
    f=sum(x["rows"] for x in results if x["grid"]==800)
    require((c,f)==(43236,1720184),"total row count mismatch")
    print(json.dumps({"status":"PYTHON_CERT_VERIFIED_FIRST_COORDINATE_ONLY","archive_sha256":sha,"manifest_sha256":MANIFEST_SHA,"coarse_rows":c,"fine_rows":f,"bound":"39/200","strict_mu_margin":"1/3200","blocks":results,"not_claimed":"No kernel replay, integral gain, owner uniqueness, or physical density proof."},indent=2))
if __name__=="__main__":
    main()
