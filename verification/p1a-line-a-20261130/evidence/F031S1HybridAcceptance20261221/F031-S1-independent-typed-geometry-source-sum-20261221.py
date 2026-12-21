"""Independent exact F031 hSource/hGeometry/hSum audit; no original recurrence or Lean."""
import collections,concurrent.futures,gzip,hashlib,itertools,json,re,urllib.request
from fractions import Fraction as F
B='https://raw.githubusercontent.com/UyNewNas/goldbach-formalization/6c4f102a4c61d4d157bd4358c43aa306488be625/verification/p1a-line-a-20261130/evidence/F031OriginalPythonCertificateAcceptance20261209/python/'
PINS={
 'REMAINING11290.json.gz':(1682560,'22e5558e9975516baff8c5221c0372755137e81be7500ee6a9e3233fb7a2e115',28484000),
 'inputs/CAP_WITNESSES.json.gz':(1058445,'04bb5af2ef2f8e6a3877f43a913f746f4a03f4fc7d1c5a1e057efad2f7f4a93e',18066954),
 'inputs/SOURCE_MAP.json':(302344,'a3e0840b052055a7514cb3f6b959f8e21976f00f389069114145e5c1dcb1335d',None),
 'inputs/trial2.json':(885631,'32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf',None),
 'inputs/P4AOriginalCompactConcretePartition.lean':(1118258,'f3b4e883b54a153b7676271c83e6c6120671520460afe12a2bea7bd7eab62801',None)}
def H(x):return hashlib.sha256(x).hexdigest()
def get(k):
 n,h,z=PINS[k]
 with urllib.request.urlopen(B+k,timeout=45) as f:
  assert f.geturl()==B+k and f.status==200;b=f.read(n+1)
 assert len(b)==n and H(b)==h
 if z:
  b=gzip.decompress(b);assert len(b)==z
 return json.loads(b) if not k.endswith('.lean') else b.decode()
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as e:
 rem,cap,sm,trial,src=e.map(get,PINS)
D=805306368000;d=F(1,100);mu=F(25,128);rho=F(19,96);theta=F(299,500);Q=1<<80
assert sm['coordinate_denominator']==rem['coordinate_denominator']==D
assert sm['original_trial2_sha256']==rem['source_trial2_sha256']==cap['trial2_sha256']==PINS['inputs/trial2.json'][1]
assert rem['source_cap_witnesses_sha256']==PINS['inputs/CAP_WITNESSES.json.gz'][1] and rem['source_map_sha256']==PINS['inputs/SOURCE_MAP.json'][1]
defs={}
for m in re.finditer(r'(?ms)^def ((?:tailRows|rows)_\d+) : List Bounds :=[ \t]*(.*?)(?:\n\s*\n)',src):
 key,v=m.groups();v=v.strip()
 if v.startswith('['):
  chunks=re.findall(r'⟨\s*(-?\d+)\s*,\s*(-?\d+)\s*,\s*(-?\d+)\s*,\s*(-?\d+)\s*⟩',v)
  rest=re.sub(r'⟨[^⟩]*⟩','',v)
  assert chunks and re.fullmatch(r'[\[\]\s,]+',rest) and len(chunks)==v.count('⟨')==v.count('⟩'), (key,v[:65])
  defs[key]=[tuple(map(int,c)) for c in chunks]
 else:
  m=re.fullmatch(r'(rows_\d+)\s*\+\+\s*(rows_\d+)',v)
  if m:defs[key]=defs[m[1]]+defs[m[2]]
  else:
   assert key=='rows_229' and v=='firstBounds :: tailRows_229'
   defs[key]=[None]+defs['tailRows_229'] # index 0 is deliberately outside drop18
root=re.search(r'^def fixedRows : List Bounds := (rows_\d+)$',src,re.M)[1]
expl=defs[root]
ids=sm['source_row_ids_dfs']; cert=rem['rows']; data=trial['leaves']
assert len(expl)==len(ids)==len(data)==11308 and sorted(ids)==list(range(len(ids))) and all(expl[i]==tuple(data[k][:4]) for i,k in enumerate(ids) if i)
assert len(cert)==11290 and rem['dfs_interval']==[18,11308]
assert [v['original_id'] for v in cert]==ids[18:]
assert [c['source_row_ids_dfs'] for c in sm['chunk_details']] and [k for c in sm['chunk_details'] for k in c['source_row_ids_dfs']]==ids
caprows=cap['rows'];by=collections.defaultdict(list)
for k,w in enumerate(caprows):by[w['leaf']].append((k,w))
bits={'x':(1,0,0),'y':(0,1,0),'xy':(1,1,0),'xz':(1,0,1),'yz':(0,1,1),'xyz':(1,1,1)}
n=wcnt=core=raw_changed=0;aggregate=0;logmap={};wits=collections.Counter()
for i,c in enumerate(cert,18):
 k=ids[i];t=data[k];b=t[:4];p=c['zpieces']
 assert (c['original_id'],c['remainder_index'],c['dfs_index'],c['coordinate_denominator'])==(k,i-18,i,D)
 assert c['source_trial_row']==t, (i,'source_trial_row')
 rx0,rx1,ry0,ry1=c['raw_path_bounds']
 normalized=[max(rx0,ry0),rx1,ry0,min(ry1,rx1)]
 assert c['normalized_bounds']==c['bounds_integer']==normalized==b, (i,b,c['raw_path_bounds'],normalized,c['normalized_bounds'],c['bounds_integer'])
 raw_changed+=normalized!=c['raw_path_bounds']
 assert tuple(b)==expl[i] and c['tree_path_refs'][-1]==-k-1
 x0,x1,y0,y1=map(lambda x:F(x,D),b)
 assert tuple(map(F,c['lean_rect']))==(x0,x1,y0,y1,0,0)
 diag=(x0,x1)==(y0,y1)
 assert 0<d<=x0<x1<=rho and 0<d<=y0<y1<=rho and (diag or y1<=x0)
 assert x1<=mu or x0>=mu
 Z=min(y1,(theta-x0-y0)/3);C=min(y0,(theta-x1-y1)/3,Z)
 assert F(c['z_cutoff'])==d and F(c['zmax'])==Z
 wlist=sorted(by[k],key=lambda pair:(pair[1]['piece'],pair[1]['subpiece']))
 assert len(wlist)==t[5]==len(p)==c['original_piece_count']
 if Z<=d: assert not p and int(t[4])==0
 lo=d
 for (widx,w),q in zip(wlist,p):
  rect=tuple(map(F,w['rect']));a,b,c0,e=map(F,w['plane'])
  assert rect[:4]==(x0,x1,y0,y1) and rect[4]==F(q['z_start'])==lo and rect[5]==F(q['stop'])
  hi=rect[5]
  assert lo<hi<=Z and (hi<=C or C<=lo) and (hi<=C)==w['core']==q['core']
  assert tuple(map(F,q['plane']))==(a,b,c0,e) and (widx,w['piece'],w['subpiece'],w['witness'])==(q['frozen_cap_row_index'],q['producer_piece_index'],q['producer_subpiece_index'],q['witness'])
  assert b<=1 and c0<=1
  wits[w['witness']]+=1
  for x,y,z in itertools.product((x0,x1),(y0,y1),(lo,hi)):
   vv=a+b*x+c0*y+e*z
   assert vv<=theta
   wname=w['witness']
   if wname=='above':
    assert x0>=mu and vv<=F(57,64)-F(3,2)*x and (not diag or b==c0)
   elif wname=='base':
    assert x1<=mu and vv<=F(153,256)-F(3,8)*z
   else:
    t0=sum(g*v for g,v in zip(bits[wname],(x,y,z)))
    assert x1<=mu and vv<=(1+t0)/2 and vv<=F(57,64)-F(3,2)*t0
  lo=hi;core+=w['core'];wcnt+=1
 assert lo==Z if Z>d else lo==d
 for k0,k1,s in ((x0,x1,'x'),(y0,y1,'y')):
  l,h=map(int,c['log_width_q80'][s]);assert 0<l<=h and logmap.setdefault(k1/k0,(l,h))==(l,h)
 n+=1;assert int(c['original_box_charge_q80'])==int(t[4]);aggregate+=int(t[4])
assert aggregate==144428569432343675334761 and sum(int(data[k][4]) for k in ids[:18])==1637284467372814195
assert aggregate+2725804391339037374==144431295236735014372135 and wcnt==91161 and n==11290
def ceil(n,d):return -((-n)//d)
def atanh(ul,uh):
 ul2=ul*ul//Q;uh2=ceil(uh*uh,Q);pl,ph=ul,uh;sl=sh=0
 for j in range(32):
  sl+=pl//(2*j+1);sh+=ceil(ph,2*j+1);pl=pl*ul2//Q;ph=ceil(ph*uh2,Q)
 return 2*sl, 2*sh+ceil(2*ph*Q,65*(Q-uh2))
L2=atanh(Q//3,ceil(Q,3))
def logpoint(a):
 if a==Q:return 0,0
 k=a.bit_length()-1-80
 if k>=0:L,U=a//(1<<k),ceil(a,1<<k)
 else:L=U=a*(1<<(-k))
 l,h=atanh((L-Q)*Q//(U+Q),ceil((U-Q)*Q,L+Q))
 return (l+k*L2[0],h+k*L2[1]) if k>=0 else (l+k*L2[1],h+k*L2[0])
for v,e in logmap.items():
 p=v.numerator*Q;q=v.denominator
 assert e==(logpoint(p//q)[0],logpoint(ceil(p,q))[1]), (v,e)
print(json.dumps(dict(status='EXACT_F031_SOURCE_GEOMETRY_DIRECT_LOGS_AND_LITERAL_SUM_PASS',native_compiles=0,
 source_sha256=PINS['inputs/P4AOriginalCompactConcretePartition.lean'][1],root=root,independent_lean_lists=len(defs),checked_order_of_remainder=n,
 all_cap_chain_pieces=wcnt,exact_eight_vertex_checks=8*wcnt,core_pieces=core,witness_counts=dict(wits),actual_lean_log_interpreter_exact_queries=len(logmap),normalized_raw_path_rectangles=raw_changed,
 original_remainder_q80=str(aggregate),mixed_q80='144431295236735014372135'),sort_keys=True))
