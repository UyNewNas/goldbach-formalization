import hashlib, importlib.util,json,sys,gzip
from fractions import Fraction as F
from pathlib import Path
d,p=map(Path,sys.argv[1:])
spec=importlib.util.spec_from_file_location('original',p)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
trialp=p.parent/'trial2.json'
trial=json.loads(trialp.read_text()); leaves=trial['leaves']
assert len(leaves)==11308
def upper(r,q):
    x0,x1,y0,y1,z0,z1=r
    a,b,c,d=q
    return a+b*(x1 if b>=0 else x0)+c*(y1 if c>=0 else y0)+d*(z1 if d>=0 else z0)
def diff(q,t):return tuple(a-b for a,b in zip(q,t))
def gates(r,q,w):
    if w=='above':
        return r[0]>=m.mu and upper(r,diff(q,(F(57,64),F(-3,2),F(0),F(0))))<=0
    if w=='base':
        return r[1]<=m.mu and upper(r,diff(q,(F(153,256),F(0),F(0),F(-3,8))))<=0
    name,bits=w
    a,b,c=bits
    return r[1]<=m.mu and upper(r,diff(q,(F(1,2),F(a,2),F(b,2),F(c,2))))<=0 and upper(r,diff(q,(F(57,64),F(-3*a,2),F(-3*b,2),F(-3*c,2))))<=0
branches=list(zip(['x','y','xy','xz','yz','xyz'],m.BRANCHES))
rows=[];empty=0; original_pieces=0; hist={};samples={}
for i,cell in enumerate(leaves):
    X0,X1,Y0,Y1=cell[:4]
    diag=X0==Y0 and X1==Y1
    assert diag or Y1<=X0
    x0,x1,y0,y1=(F(t,m.DEN) for t in cell[:4])
    zmax=min(y1,(m.theta-x0-y0)/3)
    if zmax<=m.delta:
        empty+=1;continue
    zcore=min(y0,(m.theta-x1-y1)/3,zmax)
    last=m.delta
    for j,(zl,zh,q) in enumerate(m.pieces(x0,x1,y0,y1,m.delta,zmax,diag)):
        assert last==zl and zl<zh<=zmax,(i,j,last,zl,zh,zmax)
        last=zh;original_pieces+=1
        q=tuple(map(F,q))
        cuts=[zl,zh] if not zl<zcore<zh else [zl,zcore,zh]
        for k,(zL,zH) in enumerate(zip(cuts,cuts[1:])):
            r=(x0,x1,y0,y1,zL,zH)
            assert q[1]<=1 and q[2]<=1 and upper(r,q)<=m.theta,(i,j,k)
            candidates=['above'] if x0>=m.mu else branches+['base']
            ws=[w for w in candidates if gates(r,q,w)]
            assert ws,(i,j,k,r,q)
            w=ws[0]; label=w if isinstance(w,str) else w[0]
            entry={'leaf':i,'piece':j,'subpiece':k,'rect':list(map(str,r)),'plane':list(map(str,q)),'witness':label,'core':zH<=zcore}
            rows.append(entry)
            hist[label]=hist.get(label,0)+1
            if label not in samples:samples[label]=entry
            if label not in ('base','above') and q not in [(F(1,2),*(F(t,2) for t in w[1])),(F(57,64),*(F(-3*t,2) for t in w[1]))]:
                samples.setdefault('crossing_chord',entry)
            if label=='above' and diag:samples.setdefault('above_diagonal',entry)
    assert last==zmax,(i,last,zmax)
data={'status':'EXACT_RATIONAL_SCREEN_NOT_KERNEL_CERTIFICATE','source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'trial2_sha256':hashlib.sha256(trialp.read_bytes()).hexdigest(),'leaf_count':len(leaves),'empty_leaves':empty,'original_pieces':original_pieces,'split_pieces':len(rows),'witness_counts':hist,'rows':rows}
assert len({(r['leaf'],r['piece'],r['subpiece']) for r in rows})==len(rows)
(d/'CAP_WITNESSES.json.gz').write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
pilot=list(samples.values())
def rec(values):return '⟨'+','.join('('+v+')' for v in values)+'⟩'
def row(t):
    w=t['witness']; ww='.base' if w=='base' else '.above' if w=='above' else '(.tent .'+w+')'
    return '('+rec(t['rect'])+','+rec(t['plane'])+','+ww+')'
lean='import ImbalancedChen.P2OriginalCompactPrimitive2DCap\nopen ImbalancedChen.P2OriginalCompactPrimitive2DCap\n'
for n,t in enumerate(pilot):
    w=t['witness'];ww='Witness.base' if w=='base' else 'Witness.above' if w=='above' else '(Witness.tent .'+w+')'
    lean+=f'theorem pilot{n} : check ({rec(t["rect"])} : Rect) ({rec(t["plane"])} : Plane) {ww} = true := by\n  unfold check\n  apply decide_eq_true\n  norm_num [sourceGate,upper,difference,rise,fall,bits,basePlane,hiTerm]\n'
    lean+=f'#print axioms pilot{n}\n'
(d/'src/CapPilot.lean').write_text(lean)
summary={k:v for k,v in data.items() if k!='rows'};summary['pilot']=pilot
(d/'CAP_SCREEN_SUMMARY.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps({k:v for k,v in summary.items() if k!='pilot'}))
print('pilot',len(pilot),[r['witness'] for r in pilot])
