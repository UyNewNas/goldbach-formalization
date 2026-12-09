#!/usr/bin/env python3
"""Check only the last two original G3 RowFacts predicates on pinned bytes.
Vertex calculation uses bounded signed int64 integer arithmetic; rational
floor comparisons use arbitrary precision Python integers. No float.
"""
import ast, ctypes, hashlib, json, math, struct, sys, zipfile
from pathlib import Path
from fractions import Fraction as Q
MANIFEST="f79c794c614af8b4aec78ca4601f9b6e6d58f3e47d72b72eac98f94003cca184"
ARCHIVE="5903eadd154aa06797a22a2b01399c6255b25d67d688a283630c56ef33f0c328"
def need(x,msg):
    if not x: raise ValueError(msg)
def sha(b): return hashlib.sha256(b).hexdigest()
def floor_cross(g,lo,d,A,B,saved):
    # b=A/B, u=d/H, a=C/(BH), z=Z/D, y=Y/C.
    H=1024*(lo[4]+1); Z=d*B; C=A*H-Z; D=2*H*(A-B)-Z; Y=C-2*B*H
    need(B>0 and A>2*B and A<=4*B and d>0 and C>0 and 0<Z<D and 0<=Y<C,"domain")
    z2=Z*Z; d2=D*D; z4=z2*z2; d4=d2*d2
    ln=2*Z*(105*d4*d2+35*z2*d4+21*z4*d2+15*z4*z2)
    ld=105*d4*d2*D
    y2=Y*Y; c2=C*C; y4=y2*y2; c4=c2*c2; y8=y4*y4; c8=c4*c4
    f=11*(c2-y2)
    hn=2*Y*(315*c8+105*y2*c4*c2+63*y4*c4+45*y4*y2*c2+35*y8)*f+630*y8*y2*Y
    hd=315*c8*C*f
    prod=math.prod(x+1 for x in lo)*(lo[4]+1)
    left=saved*C*A*prod*ld*hd
    right=(1<<80)*4*g*B*(C*ln*hd-Z*hn*ld)
    return left,right
def direct_floor(g,lo,d,A,B):
    b=Q(A,B);u=Q(d,1024*(lo[4]+1));a=b-u;z=u/(2*(b-1)-u);y=(a-2)/a
    low=2*sum(z**(2*j+1)/ (2*j+1) for j in range(4))
    high=2*sum(y**(2*j+1)/(2*j+1) for j in range(5))+2*y**11/(11*(1-y*y))
    return Q(4*g,math.prod(x+1 for x in lo)*(lo[4]+1))*(a*low-u*high)/(a*b)*(1<<80)
def direct_vertex(g,lo,m):
    def ss(mask,t,n):return sum(t[i] for i in range(n) if (mask>>i)&1)
    def scores(s):return ((1+s)/2,Q(57,64)-3*s/2,Q(153,256))
    mid=[Q(2*x+1,2*g) for x in lo]
    p={k:min(range(3),key=lambda j:scores(ss(k,mid,4))[j]) for k in range(1,16)}
    total=Q(0)
    for v in range(32):
        t=[Q(x+((v>>i)&1),g) for i,x in enumerate(lo)]
        new=min(scores(ss(m,t,5))[:2])
        old=max([Q(153,256)-3*t[2]/8,sum(t)+2*t[4]]+[scores(ss(k,t,4))[p[k]] for k in p])
        total+=32*g*(new-old)
    return total
def check(mp,ap,lib):
    need(sha(mp.read_bytes())==MANIFEST,"manifest")
    need(sha(ap.read_bytes())==ARCHIVE,"archive")
    m=json.loads(mp.read_text()); bs=m["blocks"]
    need(len(bs)==94 and {b["block"] for b in bs}=={f"{k}{i:04d}" for k in "CF" for i in range(47)},"blocks")
    fn=ctypes.CDLL(str(lib.resolve())).verify_vertices
    fn.argtypes=[ctypes.c_void_p,ctypes.c_int];fn.restype=ctypes.c_int
    out=[]; sample=0; strict=0
    with zipfile.ZipFile(ap) as z:
        need(len(z.namelist())==len(set(z.namelist())),"duplicate ZIP entries")
        for b in bs:
            key=b["block"];g=400 if key.startswith("C") else 800;n=b["source_count"]; data={}
            for x in b["members"]:
                raw=z.read(x["staged"]);need(len(raw)==x["bytes"] and sha(raw)==x["sha256"],"member "+key)
                dtype,shape=("<i8",(n,10)) if x["source_member"]=="cells.npy" else ("<U40",(n,))
                need(raw[:8]==b"\x93NUMPY\x01\x00" and struct.unpack_from("<H",raw,8)[0]==118,"NPY")
                need(ast.literal_eval(raw[10:128].decode())==dict(descr=dtype,fortran_order=False,shape=shape),"header")
                data[x["source_member"]]=raw[128:]
            cells=data["cells.npy"];floors=data["floors.npy"]
            need(len(cells)==80*n and len(floors)==160*n,"length")
            buf=ctypes.create_string_buffer(cells); bad=fn(buf,n);need(bad==-1,f"vertex equality {key}:{bad}")
            total=0; localstrict=0
            for j,(grid,*row) in enumerate(struct.iter_unpack("<10q",cells)):
                lo=row[:5];mask,d,A,B=row[5:]
                need(grid==g and 50*min(lo)>=g and 200*(lo[0]+1)<=39*g,"geometry")
                st=floors[160*j:160*(j+1)].decode("utf-32-le").rstrip("\0");need(st.isascii() and st.isdecimal(),"floor")
                saved=int(st);need(saved>0,"positive floor")
                L,R=floor_cross(g,lo,d,A,B,saved);need(L<=R,f"directed floor {key}:{j}")
                localstrict+=L<R;total+=saved
                if j in {0,n//2,n-1}:
                    need(direct_vertex(g,lo,mask)==d,f"Fraction vertex {key}:{j}")
                    # R/L is exact fractionBound*prefactor*2^80 / saved.
                    need(direct_floor(g,lo,d,A,B)==Q(R*saved,L),f"Fraction floor {key}:{j}")
                    sample+=1
            need(total==int(b["source_floor_sum_Q80"]),"floor total "+key)
            strict+=localstrict;out.append(dict(block=key,grid=g,rows=n,vertex_equal=n,directed_floor_pass=n,strict_floor=localstrict,floor_sum_Q80=str(total)))
    need(sum(b["rows"] for b in out)==1763420 and sum(int(b["floor_sum_Q80"]) for b in out)==1648717268323516459667,"aggregate")
    return dict(status="PYTHON_CERT_VERIFIED_REMAINING_ROWFACTS",archive_sha256=ARCHIVE,manifest_sha256=MANIFEST,rows=1763420,blocks=out,vertex_equal=1763420,directed_floor_pass=1763420,strict_floor=strict,independent_fraction_crosschecks=sample,floor_sum_Q80="1648717268323516459667",not_claimed="No Lean kernel replay or analytic/physical gain closure.")
if __name__=="__main__":
    print(json.dumps(check(*map(Path,sys.argv[1:])),indent=2))

