#!/usr/bin/env python3
"""Exact finite check of the existing P4AOriginalNewFifthOwners.Lookup.
Uses the original G3 archive and the frozen 143 typed old-bank sources.
No Lean kernel, integral transfer, or arithmetic density proof is claimed.
"""
import ast, hashlib, json, math, re, struct, sys, zipfile
from pathlib import Path
from functools import lru_cache
MANIFEST="f79c794c614af8b4aec78ca4601f9b6e6d58f3e47d72b72eac98f94003cca184"
ARCHIVE="5903eadd154aa06797a22a2b01399c6255b25d67d688a283630c56ef33f0c328"
STAGING="d75eff3aea7522676cfbec6de8dc79a44e018923"
TABLE="0dc0797fb219c2cad7d45ecb1256d20849407ac3"
def require(ok,msg):
    if not ok: raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def old_keys(root):
    p=root/"docs/source-only/20261102-resume-30s/s03_parent_jensen_geometry/STAGING_AUDIT.json"
    b=p.read_bytes();require(blob(b)==STAGING,"staging identity")
    records=json.loads(b)["original143_data_blocks"]["explicit_records"]
    require(len(records)==143,"143 source records")
    table=(root/"ImbalancedChen/Data/P1HistoricalFifthSavedTableData.lean").read_bytes()
    require(blob(table)==TABLE,"old table identity")
    order=re.findall(r"ImbalancedChen\.Data\.P1HistoricalFifthSavedDataBlock(\d{3})\.rows",table.decode())
    require(order==[f"{j:03d}" for j in range(143)],"old table order")
    lookup={Path(x["install_path"]).name:x for x in records};require(len(lookup)==143,"unique old records")
    keys=set();count=0;source_hashes=[]
    pat=re.compile(r"⟨(-?\d+),\s*!\[(-?\d+),\s*(-?\d+),\s*(-?\d+),\s*(-?\d+),\s*(-?\d+)\],\s*(-?\d+),\s*(-?\d+),\s*(-?\d+),\s*(-?\d+)⟩,?")
    for j in range(143):
        name=f"P1HistoricalFifthSavedDataBlock{j:03d}.lean";x=lookup[name];raw=(root/x["install_path"]).read_bytes()
        require(sha(raw)==x["sha256"] and len(raw)==x["bytes"],"old data source identity "+name)
        body=raw.decode().split("def rows : Array FifthWireRow := #[",1)[1].split("\n]",1)[0]
        rows=[line.strip() for line in body.splitlines() if line.strip()]
        require(len(rows)==min(2048,292633-j*2048),"old block count "+name)
        for line in rows:
            m=pat.fullmatch(line);require(m is not None,"old row syntax")
            g,*r=map(int,m.groups());k=tuple(r[:5])
            require(g==400 and all(a>=0 for a in k),"old key domain")
            keys.add(k);count+=1
        source_hashes.append(dict(file=name,sha256=x["sha256"],rows=len(rows)))
    require(count==292633 and len(keys)==292633,"old key count")
    return keys,source_hashes
@lru_cache(maxsize=400000)
def home(k):
    start=8;remaining=5;rank=0
    for t in reversed(k):
        require(start<=t<78,"parent key domain")
        rank+=math.comb(78-start,remaining)-math.comb(78-t,remaining)
        start=t+1;remaining-=1
    return rank//262144
def check(root,mp,ap):
    require(sha(mp.read_bytes())==MANIFEST,"manifest")
    require(sha(ap.read_bytes())==ARCHIVE,"archive")
    old,pins=old_keys(root);m=json.loads(mp.read_text());bs=m["blocks"]
    require(len(bs)==94 and {b["block"] for b in bs}=={f"{k}{i:04d}" for k in "CF" for i in range(47)},"blocks")
    # Match the precise order-independent coarse lookup with coarse keys for all blocks.
    ordered=sorted(bs,key=lambda b:b["block"])
    coarse={};out=[]
    with zipfile.ZipFile(ap) as z:
        require(len(z.namelist())==len(set(z.namelist())),"duplicate ZIP member")
        for b in ordered:
            bid=b["block"];fine=bid[0]=="F";g=800 if fine else 400;bn=int(bid[1:]);n=b["source_count"]
            p=next(x for x in b["members"] if x["source_member"]=="cells.npy");raw=z.read(p["staged"])
            require(len(raw)==p["bytes"] and sha(raw)==p["sha256"],"cells identity")
            require(raw[:8]==b"\x93NUMPY\x01\x00" and struct.unpack_from("<H",raw,8)[0]==118,"NPY version")
            require(ast.literal_eval(raw[10:128].decode())==dict(descr="<i8",fortran_order=False,shape=(n,10)),"NPY header")
            require(len(raw)==128+80*n,"length")
            seen={};parents=set()
            for j,(grid,*r) in enumerate(struct.iter_unpack("<10q",raw[128:])):
                k=tuple(r[:5]);require(grid==g and all(t>=0 for t in k),"grid/key")
                par=tuple(t//2 for t in k) if fine else k
                require(home(par)==bn,f"home {bid}:{j}")
                require(k not in seen,f"owner uniqueness {bid}:{j}")
                seen[k]=j;parents.add(par)
                require(par not in old,f"old exclusion {bid}:{j}")
                if fine:require(par not in coarse[bn],f"coarse exclusion {bid}:{j}")
            require(len(seen)==n,"dictionary positions")
            if not fine:coarse[bn]=set(seen)
            out.append(dict(block=bid,rows=n,home_pass=n,owner_position_unique=n,old_exclusion_pass=n,fine_coarse_exclusion_pass=n if fine else None,distinct_parents=len(parents),cells_sha256=p["sha256"]))
    require(sum(x["rows"] for x in out)==1763420,"rows")
    require(sum(x["rows"] for x in out if x["block"][0]=="C")==43236,"coarse rows")
    require(sum(x["rows"] for x in out if x["block"][0]=="F")==1720184,"fine rows")
    return dict(status="PYTHON_CERT_VERIFIED_G3_LOOKUP",archive_sha256=ARCHIVE,manifest_sha256=MANIFEST,old_table_blob=TABLE,old_staging_blob=STAGING,old_rows=len(old),old_sources=pins,rows=1763420,blocks=out,not_claimed="No Lean kernel proof or analytic/physical transfer.")
if __name__=="__main__":
    print(json.dumps(check(*map(Path,sys.argv[1:])),indent=2))

