from fractions import Fraction as F
from itertools import combinations
from zipfile import ZipFile
import sys,json,hashlib
Z=ZipFile(sys.argv[1])
mem={n.rsplit('/',1)[-1]:n for n in Z.namelist()}
pins={}
def read(n,sha=None):
 b=Z.read(mem[n]); d=hashlib.sha256(b).hexdigest()
 if sha is not None: assert d==sha,(n,d)
 pins[n]=d
 return json.loads(b)
Q=lambda xs: tuple(map(F,xs))
E=lambda h,t: h[0]+sum(a*b for a,b in zip(h[1:],t))
xx=[tuple(F(i==j+1) for i in range(7)) for j in range(6)]
con=lambda x: (F(x),)+(F(0),)*6
def plus(*ss):return tuple(map(sum,zip(*ss)))
def mult(c,A):return tuple(c*x for x in A)
def sub(A,B):return plus(A,mult(-1,B))
S=plus(*xx); R0=mult(F(1,2),plus(con(1),xx[0]))
W=sub(con(F(153,256)),mult(F(3,8),xx[2]))
H3=plus(xx[0],xx[1],mult(3,xx[2]))
H5=plus(*xx[:4],mult(3,xx[4]))
mu=F(25,128); clip=sub(plus(S,mult(3,xx[5])),con(F(1,10**6)))
def bit(m):return plus(*(xx[i] for i in range(6) if m>>i&1))
def A(m):return mult(F(1,2),plus(con(1),bit(m)))
def D(m):return sub(con(F(57,64)),mult(F(3,2),bit(m)))
def frame(a):return plus(a,con(-F(1,10**6)))
def tphys(v):
 x,y,z,a,c,r=v
 return x,y,z,(1-x)/2-y-z-3*a/2+c/2,(a-c)/2,r
chart=[xx[0],xx[1],xx[2],sub(R0,plus(*xx[:5])),sub(R0,H5),xx[5]]
def aphys(row):
 return plus(con(row[0]),*(mult(v,a) for v,a in zip(row[1:],chart)))
def faces(doc):
 return [(x['name'],Q(x['affine'])) for x in doc['affine_constraints']]
rows={}
def append(name,o,gates,is_chart,slot,mask,L,U):
 V=[Q(v) for v in o['vertices']]
 if is_chart: V=[tphys(v) for v in V]; gates=[(n,aphys(a)) for n,a in gates]
 assert V and gates and len(V)==len(set(V)),name
 # Every affine face in the recorded physical domain is verified on its full vertex list.
 for label,w in gates: assert min(E(w,v) for v in V)>=0,(name,label)
 rows[name]=dict(V=V,G=gates,slot=slot,mask=mask,L=L,U=U)
def oldbank(n,sha,kind):
 for c in read(n,sha)['cells']:
  m=c['selected_mask']
  L=D(17) if kind=='pair17' else R0
  U=frame(A(33)) if kind=='tent33' else clip
  append(c['cell_id'],c,faces(c),True,7,m,L,U)
oldbank('sixth-license-family-20261009-exact.witness.json','1b5d382a8408844ae2bd6b046cfca1dbe69ad2dc487bc2c346fa63ed552cee26','singleton')
oldbank('sixth-license-family-20261009-mask50-residual.witness.json','4963b92429c56d48eecd122bcd6cfb92724792a79d5c4fae6bcd1a433ccc330d','singleton')
oldbank('sixth-pair17-winner-20261009-exact.witness.json','b49793c95af4c365d26db27e3805b1201dc38b3af375c87d58fa5fdeb76cebbd','pair17')
p12=read('sixth-pair12-ascending-cell-20261009.witness.json','5346246a15ce0324bb2c3fcefed0e21bf0ae854208efd3971972c4718e1b4a9f')
p12g=read('sixth-pair12-ascending-cell-20261009.navigation.json')
append('pair12-fixed',p12,faces(p12g),False,7,33,A(12),clip)
oldbank('sixth-tent33-ascending-20261009.witness.json','ee7581a2069a0d0df98e08ba5660d5756d6a8ffb1a939f1f3e7debb80e48fcc4','tent33')
p34=read('sixth-tent34-ascending-upgrade-20261009.witness.json','8a86e5657dfbb23281d0e1888e8d584d5cc5c757a527fa04b9e56666f1809eb9')
for c in p34['cells']:
 append(c['cell_id'],c,faces(c),True,9,34,R0 if c['chart']==0 else D(33),frame(A(34)))
for slot,f,nav,U,d in [(11,'sixth-lower-clip-window-exact-20261009.witness.json','sixth-lower-clip-window-navigation-20261009.json',frame(A(34)),'f5988780936df45353e668a76269e47c13096011ed8f2c4353fb5dff628edd06'),(12,'sixth-lower-desc34-window-20261009.witness.json','sixth-lower-desc34-window-20261009-navigation.json',frame(D(34)),'2fd68c0da74fdfd7e46790d3704cef42a5247a030280e3077881a316adc329aa')]:
 old=read(f,d); ch=[c for c in read(nav)['records'] if c['status'].startswith('STRICT_RATIONAL_CENTER')];assert len(ch)==1 and ch[0]['pattern']==1371
 append('G'+str(slot)+'-1371',old,faces(ch[0]),False,slot,34,R0,U)
assert len(rows)==15
def mn(w,V):return min(E(w,v) for v in V)
def mx(w,V):return max(E(w,v) for v in V)
def strict(w,V):
 return mn(w,V)>=0 and mx(w,V)>0
nchecks=0
for name,p in rows.items():
 V,L,U,m=map(p.get,['V','L','U','mask'])
 D0={ 't1<mu':sub(con(mu),xx[0]), 'r<1/50':sub(con(F(1,50)),xx[5]), 'r>53/4608':sub(xx[5],con(F(53,4608))), 'H3<R0':sub(R0,H3), 'H5<R0':sub(R0,H5), 'a<b':sub(U,L), 'S+r<a':sub(L,plus(S,xx[5])), 'b<S+3r':sub(plus(S,mult(3,xx[5])),U), 'M<A':sub(A(m),U),'M<D':sub(D(m),U),'M>half':sub(U,con(F(1,2)))}
 D0.update((f't{j+1}>t{j+2}',sub(xx[j],xx[j+1])) for j in range(5))
 for j in range(6):
  D0[f'full{j}']=sub(U,plus(*xx[:j],mult(2,xx[j])))
  if not(m>>j&1):D0[f'comp{j}']=sub(U,plus(bit(m),*(xx[i] for i in range(j) if not(m>>i&1)),mult(2,xx[j])))
 for g,w in D0.items(): assert strict(w,V),(name,g,mn(w,V),mx(w,V))
 assert mn(sub(L,W),V)>=0,name
 for k in range(1,32):
  assert any(mn(sub(L,H),V)>=0 for H in (A(k),D(k))),(name,k)
 nchecks+=len(D0)+32
 p['G']+=list(D0.items())
print('rows',[(n,p['slot'],p['mask'],len(p['V'])) for n,p in rows.items()])
print('affine_geometry_checks',nchecks,'vertices',sum(len(p['V']) for p in rows.values()))
counts={'separated':0,'height_order':0,'unresolved':0}
for (n,p),(m,q) in combinations(rows.items(),2):
 v,w=p['V'],q['V']
 sep=next(((s,label,a) for s,g,X,Y in [(n,p['G'],v,w),(m,q['G'],w,v)] for label,a in g if strict(a,X) and mx(a,Y)<=0),None)
 if sep is not None:
  counts['separated']+=1
  s,label,aff=sep
  X,Y=(v,w) if s==n else (w,v)
  print('separator',n,m,'row_owner',s,'gate',label,'affine',','.join(map(str,aff)),'max_inside',str(mx(aff,X)),'max_other',str(mx(aff,Y)))
  continue
 order=next(((s,t,h,X) for s,t,P,Q in [(n,m,p,q),(m,n,q,p)] for h in [sub(Q['L'],P['U'])] for X in [v,w] if mn(h,X)>=0),None)
 if order is not None:
  counts['height_order']+=1
  s,t,h,X=order
  print('price_order',s,t,'gap',list(map(str,h)),'min',str(mn(h,X)))
  continue
 counts['unresolved']+=1
 print('unresolved',n,m)
assert counts=={'separated':105,'height_order':0,'unresolved':0},counts
print('retained_geometry_pairs',counts)
for n,h in pins.items():print('source',h,n)


import re
from pathlib import Path
blob = (sys.argv[3].encode() if sys.argv[2]=='--literal-text' else Path(sys.argv[2]).read_bytes())
assert hashlib.sha1((f'blob {len(blob)}\0').encode()+blob).hexdigest()=='00430bac212b2d4aa73007bd7390b67a2450d4c9'
assert hashlib.sha256(blob).hexdigest()=='888e209355838ba91c9ff1d015ff8644b168bf4c4054dc94a2ecf1d978644578'
txt=blob.decode()
metadata={}
for k in ['stage','mask','descending','mapped','comparisonChart','licenseIndex']:
 match=re.search(r'def '+k+r' :[^\n]*\n[\s\S]*?!\[([\s\S]*?)\]',txt)
 metadata[k]=re.sub(r'\s','',match.group(1)).split(',')
array=[]
for j in range(19):
 s=txt.index(f'private def rowsCell{j} :')
 e=txt.index('  ]',s)
 a=re.findall(r'!\[([^\]]+)\]',txt[s:e])
 array.append([re.sub(r'[()\s]','',x).split(',') for x in a])
print('literal_git_blob','00430bac212b2d4aa73007bd7390b67a2450d4c9')
raw_literal={'arrays':array,'metadata':metadata}


def leaf_label(label,pattern,branch):return f'{label}-{pattern}-branch{branch}'
matches={}
def literal_match(label, doc, fg, coord_chart=None):
 V0=[Q(v) for v in doc['vertices']]
 found=[]
 for j,a in enumerate(raw_literal['arrays']):
  if list(map(Q,a))==[p for _,p in fg]: found.append(j)
 if len(found)==1:
  j=found[0];assert j not in matches,(j,label)
  data=raw_literal['metadata']; real_chart=data['mapped'][j]=='true'
  if coord_chart is not None: assert coord_chart==real_chart
  matches[j]=(label,doc,fg,real_chart)
 else:
  assert found==[],found
  print('not_literal_action',label)
for n in ['sixth-tent33-descending-20261009.witness.json','sixth-tent34-ascending-upgrade-20261009.witness.json','sixth-tent34-descending-upgrade-20261009.witness.json','sixth-nonsingleton-freecap-20261009.witness.json']:
 for c in read(n)['cells']:
  literal_match(c.get('cell_id',leaf_label('nonsingleton',c['pattern'],c.get('newbranch'))),c,faces(c),'nonsingleton' not in n)
for label,fn,ng in [('G11','sixth-lower-clip-window-exact-20261009.witness.json','sixth-lower-clip-window-navigation-20261009.json'),('G12','sixth-lower-desc34-window-20261009.witness.json','sixth-lower-desc34-window-20261009-navigation.json')]:
 c=next(x for x in read(ng)['records'] if x['status'].startswith('STRICT_RATIONAL_CENTER'))
 literal_match(label+'-1371',read(fn),faces(c),False)
for f in ['sixth-lower-mask33-cells','sixth-lower-mask33-upgrade','sixth-lower-mask50-cells']:
 cells=read(f+'-20261009.witness.json')['cells']
 nav=read(f+'-20261009-navigation.json')['records']
 for c in cells:
  b=next(x for x in nav if all(x[k]==c[k] for k in ['pattern','cap_branch']))
  literal_match(leaf_label(f,c['pattern'],c['cap_branch']),c,faces(b),False)
print('matched_later_literal_ids',len(matches),sorted(matches))
assert sorted(matches)==list(range(19))
count=0;nvert=0
for j,(label,c,fg,ch) in sorted(matches.items()):
 V=[Q(v) for v in c['vertices']]
 for n,a in fg:assert mn(a,V)>=0,(label,n)
 if ch: V=[tphys(v) for v in V]
 m=int(raw_literal['metadata']['mask'][j])
 u0=D(m) if raw_literal['metadata']['descending'][j]=='true' else A(m)
 U=frame(u0)
 C=int(raw_literal['metadata']['comparisonChart'][j]); L=[R0,D(33),A(34),D(17)][C]
 assert strict(sub(U,L),V),label
 checks={'r>53/4608':sub(xx[5],con(F(53,4608))), 'r<1/50':sub(con(F(1,50)),xx[5]),'x<mu':sub(con(mu),xx[0]),'H3<R0':sub(R0,H3),'H5<R0':sub(R0,H5),'L<U':sub(U,L),'U<S+3r':sub(plus(S,mult(3,xx[5])),U),'S+r<L':sub(L,plus(S,xx[5])),'below asc':sub(A(m),U),'below desc':sub(D(m),U),'half':sub(U,con(F(1,2)))}
 checks.update((f't{i+1}>t{i+2}',sub(xx[i],xx[i+1])) for i in range(5))
 checks.update((f'full{i}',sub(U,plus(*xx[:i],mult(2,xx[i])))) for i in range(6))
 checks.update((f'comp{i}',sub(U,plus(bit(m),*(xx[k] for k in range(i) if not(m>>k&1)),mult(2,xx[i])))) for i in range(6) if not(m>>i&1))
 for name,a in checks.items():assert strict(a,V),(j,label,name,mn(a,V),mx(a,V))
 assert mn(sub(L,W),V)>=0,label
 for k in range(1,32):
  assert any(mn(sub(L,H),V)>=0 for H in (A(k),D(k))),(j,label,k)
 nvert+=len(V);count+=len(checks)+32
 print('literal_action',j,label,'epoch',raw_literal['metadata']['stage'][j],'mask',m,'vertices',len(V))
print('all_19_later_geometry_checks',count,'vertices',nvert,'literal_rows',sum(len(a) for a in raw_literal['arrays']))
for n,p in sorted(pins.items()): print('all_source',p,n)
