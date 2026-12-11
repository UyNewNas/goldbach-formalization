import gzip,json,hashlib,pathlib,collections
import os
root=pathlib.Path(os.environ.get('F031_FROZEN_ROOT','/workspace/f031-atomic-blueprint-20261210'))
out=pathlib.Path(__file__).parent
def read(n):
 with gzip.open(root/n,'rt') as f:
  yield from map(json.loads,f)
def digest(v):
 return hashlib.sha256(json.dumps(v,sort_keys=True,separators=(',',':')).encode()).hexdigest()
chunks=json.load(open(root/'F031_D04_SOURCE_CHUNKS.json'))['chunks']
owner={}; batches={}
for c in chunks:
 lo,hi=c['start_dfs'],c['stop_dfs_exclusive']
 assert hi-lo==c['rows']
 for i,a in enumerate(range(lo,hi,8)):
  b=(c['ref'],i); z=min(hi,a+8)
  batches[b]={'chunk':c['ref'],'batch':i,'lo':a,'hi':z,'I':set(),'L':set(),'charge':0,'pieces':0,'rows':0}
  for j in range(a,z):
   assert j not in owner
   owner[j]=b
assert sorted(owner)==list(range(18,11308))
for r in read('F031_N02_ROW_CHARGES.jsonl.gz'):
 b=batches[owner[r['dfs']]];b['charge']+=int(r['upper_Q80']);b['rows']+=1;b['pieces']+=r['piece_count']
for r in read('F031_V3_PIECE_LOCAL.jsonl.gz'):
 b=batches[owner[int(r['row'].split('.')[-1])]]
 b['I'].update(x['id'] for x in r['integral_refs'])
for r in read('F031_V3_LOG_QUERIES.jsonl.gz'):
 for row,axis in r['consumers']:
  b=batches[owner[int(row.split('.')[-1])]]
  b['L'].add(r['q'])
deps={}
for fname in ['F031_V3_INTEGRAL_LOCAL.jsonl.gz','F031_V3_PRIMITIVE_LOCAL.jsonl.gz','F031_V3_POINT_MAP.jsonl.gz','F031_V3_RAW_POINTS.jsonl.gz']:
 for r in read(fname):
  assert r['id'] not in deps
  deps[r['id']]=r['deps']
manifest=[];block=[]; exact=[];globalkeys={'T':set(),'A':set(),'L':set()}; allpieces=0;allcharge=0
for key,b in batches.items():
 assert b['rows']==b['hi']-b['lo'] and b['I'] and b['L']
 seen=set(); stack=list(b['I']); t=set();a=set()
 while stack:
  x=stack.pop()
  if x in seen:continue
  seen.add(x)
  if x.startswith('T.'):t.add(int(x[2:]))
  elif x.startswith('A.'):a.add(int(x[2:]))
  else:stack.extend(deps[x])
 assert all(0<=i<=196608 for i in t) and all(0<=i<=163840 for i in a)
 keys={'T':sorted(t),'A':sorted(a),'L':sorted(b['L'])}
 for k,v in keys.items():globalkeys[k].update(v)
 tmap=collections.defaultdict(list); amap=collections.defaultdict(list)
 for i in keys['T']:
  if i<=32768:tmap['initial'].append(i)
  else:tmap[str((i-32769)//128)].append((i-32769)%128)
 for n in keys['A']:
  tile=min(n//128,1279);amap[str(tile)].append(n-128*tile)
 row={k:v for k,v in b.items() if k not in ('I','L')}
 row['charge']=str(row['charge']);row['counts']={k:len(v) for k,v in keys.items()}
 row['counts']['I']=len(b['I']);row['T_tiles']=len(tmap);row['A_tiles']=len(amap);row['demand_sha256']=digest(keys)
 manifest.append(row)
 exact.append(dict(row,keys=keys,table_owners=dict(tmap),prefix_owners=dict(amap)))
 if key[0]==443:block.append(dict(row,keys=keys,table_owners=dict(tmap),prefix_owners=dict(amap)))
 allpieces+=b['pieces'];allcharge+=b['charge']
assert len(block)==24 and sum(b['rows'] for b in block)==187
assert sum(int(b['charge']) for b in block)==633014006619969263394
assert allcharge==144428569432343675334761
summary={'status':'HOST_CENSUS_NOT_LEAN_PROOF','rows':len(owner),'chunks':len(chunks),'batches':len(batches),'pieces':allpieces,'charge':str(allcharge),'global_keys':{k:len(v) for k,v in globalkeys.items()},'block443':{'batches':len(block),'rows':sum(b['rows'] for b in block),'pieces':sum(b['pieces'] for b in block),'unique_keys':{k:len(set().union(*(set(b['keys'][k]) for b in block))) for k in ('T','A','L')},'max_batch_keys':{k:max(b['counts'][k] for b in block) for k in ('T','A','L')}},'batch_manifest_sha256':digest(manifest),'block443_demands_sha256':digest(block)}
(out/'GLOBAL_BATCH_DEMAND_MANIFEST.json').write_text(json.dumps(manifest,separators=(',',':'))+'\n')
(out/'BLOCK443_BATCH_DEMANDS.json').write_text(json.dumps(block,separators=(',',':'))+'\n')
(out/'SUMMARY.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
# Whole-stream input coverage audit. Base-table values are supplied by initial_prefix.
tr={r['i'] for r in read('F031_D04_TABLE_NODES.jsonl.gz')}
ar={r['n'] for r in read('F031_D04_PREFIX_VALUES.jsonl.gz')}
lr={r['q'] for r in read('F031_V3_LOG_QUERIES.jsonl.gz')}
missingT=sorted(i for i in globalkeys['T'] if i>32768 and i not in tr)
missingA=sorted(globalkeys['A']-ar)
missingL=sorted(globalkeys['L']-lr)
assert not missingT and not missingA and not missingL
expected={r['dfs']:r['piece_count'] for r in read('F031_N02_ROW_CHARGES.jsonl.gz')}
pieces=collections.Counter(int(r['row'].split('.')[-1]) for r in read('F031_V3_PIECE_LOCAL.jsonl.gz'))
assert expected==dict(pieces)
axes=collections.Counter((int(row.split('.')[-1]),axis) for r in read('F031_V3_LOG_QUERIES.jsonl.gz') for row,axis in r['consumers'])
assert axes==collections.Counter((i,a) for i in owner for a in ('x','y'))
with gzip.open(out/'GLOBAL_BATCH_EXACT_DEMANDS.jsonl.gz','wt') as f:
 for b in exact: f.write(json.dumps(b,separators=(',',':'))+'\n')
audit={'status':'HOST_INPUT_CLOSURE_PASS_NOT_LEAN_PROOF','manifest_sha256':digest(manifest),'exact_demand_sha256':digest(exact),'missing_T':missingT,'missing_A':missingA,'missing_L':missingL,'initial_T_count':sum(i<=32768 for i in globalkeys['T']),'row_piece_count_matches':len(expected),'axis_consumer_matches':len(axes),'total_batches':len(exact)}
(out/'INPUT_CLOSURE_AUDIT.json').write_text(json.dumps(audit,indent=2)+'\n')
print(json.dumps(audit,indent=2))
# Design generator uses any pinned batch in the current leaf, preserving the same code shape.
# Select a chunk and batch through environment variables; default uses two validated Block443 examples.
sel=os.environ.get('F031_CHUNK_BATCH')
selected=[b for b in exact if (b['chunk'],b['batch'])==tuple(map(int,sel.split(':')))] if sel else [block[0],block[-1]]
assert selected
assert all(b['chunk']==443 for b in selected), 'only Block443 source module is implemented in this pilot generator; production chunk generator is a separate fixed template'

tk=set().union(*(set(b['keys']['T']) for b in selected));ak=set().union(*(set(b['keys']['A']) for b in selected));lk=set().union(*(set(b['keys']['L']) for b in selected))
T={r['i']:r['value'] for r in read('F031_D04_TABLE_NODES.jsonl.gz') if r['i'] in tk}
A={r['n']:r['value'] for r in read('F031_D04_PREFIX_VALUES.jsonl.gz') if r['n'] in ak}
L={r['q']:r['value'] for r in read('F031_V3_LOG_QUERIES.jsonl.gz') if r['q'] in lk}
assert set(T)==tk and set(A)==ak and set(L)==lk
for b in selected:
 suf=f"{b['batch']:02}";ns=f'F031V31Block443Actual{suf}'
 s=['import Block443BatchedComposition','open ImbalancedChen','open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast','open P2OriginalCompactPrimitive2DCheckedRows P2OriginalCompactPrimitive2DQuery','open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf','open P2OriginalCompactOriginalCertificateAcceptance','open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition','open Certificates.P2HistoricQ80DefectLookup','open F031V31 F031V31Block443Batched',f'namespace {ns}']
 s+=['def tableValues : List (ℕ × HistoricNode) := [',',\n'.join(f'  ({j}, ⟨'+', '.join(T[j])+'⟩)' for j in b['keys']['T']),']']
 s+=['def prefixValues : List (ℕ × Pair) := [',',\n'.join(f'  ({j}, ('+', '.join(A[j])+'))' for j in b['keys']['A']),']']
 def rq(q):
  a=q.split('/')
  return f'(({a[0]} : ℚ) / {a[1]})' if len(a)==2 else f'({q} : ℚ)'
 s+=['def logs : List (ℚ × I80) := [',',\n'.join('  ('+rq(q)+', ⟨'+', '.join(L[q])+'⟩)' for q in b['keys']['L']),']',
 'def t : TableProvider := fun i => fetchO i tableValues','def a : PrefixProvider := fun n => fetchO n prefixValues','def l : LogProvider := logCatalog logs',
 'theorem logs_checked : logs.all (fun e => checkLog e.1 e.2)=true := by decide +kernel',
 f'theorem geometry_checked : rows{suf}.all (geometryCheck l)=true := by decide +kernel',
 f'theorem numeric_checked : rows{suf}.all (numericCheck (directIntegral t a) l)=true := by decide +kernel',
 'def batchInput (r : ℕ → HistoricNode) (p : ℕ → Pair)',
 '    (hT : ∀ i, i ≤ 196608 → lookup tableArray i=r i)',
 '    (hA : ∀ n, n ≤ 163840 → fastPrimitive n=p n)',
 '    (hTb : ∀ e ∈ tableValues, e.1 ≤ 196608 ∧ r e.1=e.2)',
 '    (hAb : ∀ e ∈ prefixValues, e.1 ≤ 163840 ∧ p e.1=e.2) : BatchInputs := by',
 '  exact ⟨t,a,l,tableCatalog_sound r hT tableValues hTb,prefixCatalog_sound p hA prefixValues hAb,logCatalog_sound logs logs_checked⟩',
 f'end {ns}',*[f'#print axioms {ns}.{n}' for n in ['logs_checked','geometry_checked','numeric_checked','batchInput']]]
 (out/'src'/f'Block443Actual{suf}.lean').write_text('\n'.join(s)+'\n')
