"""Exact original-cell max-pulling lower-hull certificates. Lean checks all outputs."""
from pathlib import Path
from fractions import Fraction as Q
import json,math
R=Path('/workspace/goldbach-research')
G=json.loads((R/'eighth-third-minorant-extension-20261009-a23-s23_low-00-cell.witness.json').read_text())
V=[[Q(1)]+list(map(Q,x)) for x in G['vertices']];rows=[r['vertex_ids'] for r in G['simplices']]
def inv(A):
 n=len(A); B=[x[:]+[Q(i==j) for j in range(n)] for i,x in enumerate(A)]
 for j in range(n):
  k=next(i for i in range(j,n) if B[i][j]);B[j],B[k]=B[k],B[j];a=B[j][j];B[j]=[x/a for x in B[j]]
  for i in range(n):
   if i!=j:
    a=B[i][j];B[i]=[x-a*y for x,y in zip(B[i],B[j])]
 return [x[n:] for x in B]
B=65536
h=[-B**i for i in range(len(V))]
planes=[[sum(a*b for a,b in zip(r,[h[i] for i in ids])) for r in inv([V[i] for i in ids])] for ids in rows]
assert all(sum(a*b for a,b in zip(p,v))<=hi for p in planes for v,hi in zip(V,h))
assert all(sum(a*b for a,b in zip(p,V[i]))==h[i] for p,ids in zip(planes,rows) for i in ids)
assert len(set(tuple(p) for p in planes))==56
for t in range(2,100):
 x=[t**i for i in range(1,9)]
 if len(set(sum(a*b for a,b in zip(p,[1]+x)) for p in planes))==56: break
else:raise ValueError('no separating point')
nums=[];dens=[]
for p in planes:
 d=math.lcm(*(x.denominator for x in p));nums.append([int(x*d) for x in p]);dens.append(d)
Path('g19-cell00-lift.json').write_text(json.dumps({'B':B,'testPoint':x,'nums':nums,'dens':dens},indent=2))
print('CERTIFICATE_READY','B',B,'testPoint',x,'planes',len(nums),'max integer digits',max(len(str(abs(x))) for r in nums for x in r))
