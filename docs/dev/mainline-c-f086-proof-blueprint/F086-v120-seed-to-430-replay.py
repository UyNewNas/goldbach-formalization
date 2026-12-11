#!/usr/bin/env python3
"""F086 V120: independent exact replay of the frozen 106-action table.
Usage: python F086-v120-seed-to-430-replay.py /path/to/verification/data
Numeric recurrence only: does not certify the analytic action inequalities.
"""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
import json, sys

root=Path(sys.argv[1])
Q=2**80
sources={
 "certify_finite_step_table.json":"b0bcb7ab58b9fdc90bc03d048acaf2a4472d825c",
 "certify_finite_w2_action_bank.json":"986863fcbd9070b0c2fb7e1d95f35e545346859c",
 "expanded-w2-midpoint-bank33-v1.json":"f7a744d2739a0d7b56e41f711658fea4ba126613",
 "expanded-w2-midpoint-table248-v1.json":"b5df1fe8c616b26204892f6f646f33cf79603d1b",
 "table-k-feedback-pilot-20261009.json":"206caacdd9c388a17ef023c594df822e91325b00",
 "fixed-action-stationarity-pilot-20261009.json":"e4a1987399373efba5b9c766d4504a43e5e3c975",
}
def load(name):
    raw=(root/name).read_bytes()
    assert sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==sources[name],name
    return json.loads(raw)
w1,o,e,old,mid,final=map(load,sources)
f=next(a for a in final["arms"] if F(a["K"])==F(6761767,1000000))
bases={(r["kind"],r["index"]):int(r["base"]) for r in f["action_constants"]}
assert len(bases)==106
assert len(mid["updates"])==106
direct_diffs=[]
for row in mid["updates"]:
    anchor,km,kf,slope=map(F,(row["anchor_K"],mid["K"],f["K"],row["affine_slope_lower"]))
    assert anchor>=km>=kf and slope>=0
    old_base=int(row["old_base"])
    new_base=old_base+(Q*(anchor-km)*slope)//1
    assert new_base==int(row["new_base"])
    final_base=new_base+(Q*(km-kf)*slope)//1
    assert final_base==bases[row["kind"],row["index"]]
    direct_diffs.append(old_base+(Q*(anchor-kf)*slope)//1-final_base)
assert sorted(direct_diffs)==[0]*55+[1]*51
logs=list(map(int,w1["log_weight_lower_numerators"]))
assert len(logs)==200
for j,v in enumerate(logs):
    z=F(1,101+2*j)
    lower=2*sum(z**(2*k+1)/(2*k+1) for k in range(16))
    assert 0<=F(v,Q)<=lower
rows=[]
def weights(groups):
    return [(int(j),int(l)) for g in groups for j,l,_ in g["weights"]]
for i,r in enumerate(w1["candidate_bank"]):
    rows.append(("W1",i,F(r["s"]),1,[(r["point_index"],1)],[(j,int(l)) for j,l in r["feedback_weights"]],[],r["targets"]))
for kind,bank in [("W2_original",o),("W2_expanded",e)]:
    for i,r in enumerate(bank["actions"]):
        rows.append((kind,i,F(r["parameters"][0]),5,r["Gamma1_points"],weights(r["negative_h_weights"]),weights(r["ordinary_pair_H_weights"]),r["targets"]))
assert len(rows)==106
assert { (k,i) for k,i,*_ in rows}==set(bases)
for k,i,s,d,points,hw,Hw,targets in rows:
    assert sorted(targets)==[j for j in range(200) if F(51+j,50)<=s]
    assert all(0<=j<200 and l>=0 for j,l in points+hw+Hw)
assert sum(len(r[4]) for r in rows)==142
assert sum(len(r[5]) for r in rows)==5908
assert sum(len(r[6]) for r in rows)==5852
assert sum(len(r[7]) for r in rows)==8378
H=[Q*2327//100000 if i<60 else 0 for i in range(200)]
h=[0]*200
checks={248:old,312:mid,430:f}
first_fixed=None
for n in range(1,431):
    sh=[0]*201;sH=[0]*201
    for i in range(199,-1,-1):
        sh[i]=sh[i+1]+h[i]*logs[i]//Q
        sH[i]=sH[i+1]+H[i]*logs[i]//Q
    A=H.copy(); B=h.copy()
    for i in range(50,200):
        A[i]=max(A[i],sh[max(50,i-49)])
        B[i]=max(B[i],sH[i-49])
    for kind,i,s,d,pts,hw,Hw,targets in rows:
        z=sum(m*H[j] for j,m in pts)+sum(w*h[j]//Q for j,w in hw)+sum(w*H[j]//Q for j,w in Hw)
        c=bases[kind,i]+z//d
        for j in targets:A[j]=max(A[j],c)
    if first_fixed is None and A==H and B==h:first_fixed=n
    H,h=A,B
    if n in checks:
        r=checks[n]
        old_entries=list(map(int,r["H_cell_lower_numerators"]+r["h_cell_lower_numerators"]))
        diff=[x-y for x,y in zip(H+h,old_entries)]
        assert len(diff)==400 and min(diff)>=0
        improved=sum(x>0 for x in diff)
        assert improved==({248:350,312:350,430:0}[n])
        assert max(diff)=={248:3643385867946587417,312:338077733124289951,430:0}[n]
        print(n,"shortfalls",sum(x<0 for x in diff),"improved",improved,"maxdiff",max(diff),"H0",H[0])
assert first_fixed==154
assert H[0]==37052565421922458792801
print("PASS 106 actions, 200 log lower bounds, 430 simultaneous rounds; first unchanged transition",first_fixed)
