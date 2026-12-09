#!/usr/bin/env python3
"""Original G3 archive: exact Geometry, scalar range/ratio, and saved-floor totals.
Does not certify vertexSum equality, directed fractionBound, or Lean integral closure.
"""
import ast, hashlib, json, struct, zipfile, sys
from pathlib import Path
from fractions import Fraction as Q
import re

MANIFEST="f79c794c614af8b4aec78ca4601f9b6e6d58f3e47d72b72eac98f94003cca184"
ARCHIVE="5903eadd154aa06797a22a2b01399c6255b25d67d688a283630c56ef33f0c328"
def require(ok,msg):
    if not ok: raise ValueError(msg)
def digest(b): return hashlib.sha256(b).hexdigest()
def data(raw,dtype,shape):
    require(raw[:8]==b"\x93NUMPY\x01\x00","NPY version")
    off=10+struct.unpack_from("<H",raw,8)[0]
    require(off==128,"NPY header length")
    h=ast.literal_eval(raw[10:off].decode("ascii"))
    require(h==dict(descr=dtype,fortran_order=False,shape=shape),"NPY header")
    # Match Lean expectedHeader bytes, not merely parsed header.
    shape_text=repr(shape)
    desc="{"+f"'descr': '{dtype}', 'fortran_order': False, 'shape': {shape_text}, "+"}"
    require(raw[10:128]==desc.encode()+b" "*(117-len(desc))+b"\n","literal NPY header")
    return memoryview(raw)[off:]
def support_planes(mask):
    I=[int(bool(mask&(1<<i))) for i in range(5)]
    gates=[(32,[0]*5)]
    for j in range(5):
        gates.append((0,[64*(int(i<j)+2*int(i==j)) for i in range(5)]))
        if not I[j]:
            gates.append((0,[64*(I[i]+int(i<j and not I[i])+2*int(i==j)) for i in range(5)]))
    return [(c-d,[a-b for a,b in zip(v,w)])
            for c,v in [(32,[32*x for x in I]),(57,[-96*x for x in I])]
            for d,w in gates]
def lower_fn(planes):
    # each plane c + sum a_i t_i, scaled by 64*g or 256*g
    terms=[]
    for c,v in planes:
        terms.append(f"({c}*g+{sum(min(0,a) for a in v)}"+"".join(f"+({a})*x{i}" for i,a in enumerate(v) if a)+")")
    return eval("lambda g,x0,x1,x2,x3,x4: min("+",".join(terms)+")",{"__builtins__":{},"min":min})
GATES={m:lower_fn(support_planes(m)) for m in range(17,32)}
# historyGapPlane coefficients scaled by 256; all nonpositive so upper corner.
H=[(128,-128,-256,-768),(228,-640,-256,-768),
   (128,-128,-128,-768),(228,-640,-640,-768),
   (128,-128,-128,-640),(228,-640,-640,-1152),
   (153,-256,-256,-864),(128,-128,-256,-640),
   (228,-640,-256,-1152),(128,-256,-128,-640),(228,-256,-640,-1152)]
def third(g,x,y,z):
    p=[c*g+a*x+b*y+d*z for c,a,b,d in H]
    return max(min(p[0],p[1]),min(p[2],p[3]),min(p[4],p[5]),p[6],min(p[7],p[8]),min(p[9],p[10]))
def ratio_ok(g,lo,m,A,B):
    # 64*B times the affine deficit; original A/B is positive.
    for c,k in [(32,32),(57,-96)]:
        v=[64*B - k*B*int(bool(m&(1<<i))) + (64*A if i==4 else 0) for i in range(5)]
        if -c*B*g+sum(a*x+min(a,0) for a,x in zip(v,lo))>=0: return True
    return False
def check(mp,ap):
    require(digest(mp.read_bytes())==MANIFEST,"manifest SHA")
    require(digest(ap.read_bytes())==ARCHIVE,"archive SHA")
    m=json.loads(mp.read_text()); out=[]
    with zipfile.ZipFile(ap) as z:
        names=z.namelist(); require(len(names)==len(set(names)),"duplicate ZIP entry")
        require(len(m["blocks"])==94 and {b["block"] for b in m["blocks"]}=={f"{k}{i:04d}" for k in "CF" for i in range(47)},"coverage")
        for b in m["blocks"]:
            key=b["block"]; g=400 if key[0]=="C" else 800; n=b["source_count"]
            members={}
            for item in b["members"]:
                raw=z.read(item["staged"])
                require(len(raw)==item["bytes"] and digest(raw)==item["sha256"],"member identity "+key)
                members[item["source_member"]]=raw
            cells=data(members["cells.npy"],"<i8",(n,10)); floors=data(members["floors.npy"],"<U40",(n,))
            require(len(cells)==80*n and len(floors)==160*n,"wire length "+key)
            total=0; gm=None; tm=None
            for j,(grid,x0,x1,x2,x3,x4,mask,d,A,B) in enumerate(struct.iter_unpack("<10q",cells)):
                lo=(x0,x1,x2,x3,x4)
                require(grid==g and 50*min(lo)>=g and 200*(x0+1)<=39*g and x0>x1>x2>x3>x4 and 17<=mask<=31 and d>0 and B>0,"Geometry simple "+key+":"+str(j))
                gate=GATES[mask](g,*lo); tg=third(g,x0+1,x1+1,x2+1)
                require(1600*gate>=64*g and 1600*tg>=256*g,"Geometry margins "+key+":"+str(j))
                require(400*min(lo)>=g and 96*(max(lo)+1)<=19*g and 2*B<A<=4*B and d*B<=1024*(x4+1)*(A-2*B),"RowFacts scalar "+key+":"+str(j))
                require(ratio_ok(g,lo,mask,A,B),"RowFacts ratio "+key+":"+str(j))
                raw=bytes(floors[160*j:160*(j+1)])
                st=raw.decode("utf-32-le").rstrip("\0")
                require(st.isascii() and st.isdecimal(),"saved? "+key+":"+str(j))
                v=int(st); require(v>0,"saved positivity "+key+":"+str(j))
                total+=v; gm=gate if gm is None else min(gm,gate); tm=tg if tm is None else min(tm,tg)
            require(total==int(b["source_floor_sum_Q80"]),"block sum "+key)
            out.append(dict(block=key,grid=g,rows=n,floor_sum_Q80=str(total),gate_min_scaled_64g=gm,third_min_scaled_256g=tm))
    require(sum(b["rows"] for b in out)==1763420,"rows total")
    require(sum(int(b["floor_sum_Q80"]) for b in out)==1648717268323516459667,"floor total")
    return dict(status="PYTHON_CERT_VERIFIED_GEOMETRY_AND_FLOOR_AGGREGATE",archive_sha256=ARCHIVE,manifest_sha256=MANIFEST,blocks=out,rows=1763420,floor_sum_Q80="1648717268323516459667",not_claimed=["RowFacts vertexSum equality","RowFacts directed fractionBound","Lean kernel proof","physical gain"])
if __name__=="__main__":
    print(json.dumps(check(Path(sys.argv[1]),Path(sys.argv[2])),indent=2))

