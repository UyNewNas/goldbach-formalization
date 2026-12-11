"""Design-only emitter: exact original payload and sparse catalog, no recurrence generation."""
import argparse, collections, fractions, gzip, hashlib, json, pathlib, os
F=fractions.Fraction
WS=pathlib.Path(os.environ.get('F031_WORKSPACE','/workspace'))
ROOT=WS/'f031-atomic-blueprint-20261210'
DEMAND=WS/'f031-v31-block443-provider-probe.biVhI1/GLOBAL_BATCH_EXACT_DEMANDS.jsonl.gz'
TRIAL=WS/'f031-slava-fallback-20261206/primitive-2d-screen-20261206/trial2.json'
MAP=WS/'f031-concrete-partition-20261208.ucf4n151/SOURCE_MAP.json'
CAP=WS/'f031-cap-20261207/CAP_WITNESSES.json.gz'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):
 with gzip.open(p,'rt') as f: yield from map(json.loads,f)
def digest(x): return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def rat(x):
 a=str(x).split('/')
 return f'(({a[0]} : ℚ) / {a[1]})' if len(a)==2 else f'({a[0]} : ℚ)'
def node(v):return '⟨'+', '.join(map(str,v))+'⟩'
def pair(v):return '('+', '.join(map(str,v))+')'
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--out',type=pathlib.Path,required=True);ap.add_argument('--batch',action='append',default=[]);ap.add_argument('--split-numeric',action='append',default=[]);a=ap.parse_args()
 for p,h in [(TRIAL,'32ea962dc334a34f639bdcaeb3d8e2a74ca5099beb58eb340328ab62e7160edf'),(MAP,'a3e0840b052055a7514cb3f6b959f8e21976f00f389069114145e5c1dcb1335d'),(CAP,'04bb5af2ef2f8e6a3877f43a913f746f4a03f4fc7d1c5a1e057efad2f7f4a93e')]: assert sha(p)==h,p
 raw=json.loads(TRIAL.read_text())['leaves'];sm=json.loads(MAP.read_text()); order=[i for c in sm['chunk_details'] for i in c['source_row_ids_dfs']];assert sorted(order)==list(range(11308))
 chunks={c['ref']:c for c in json.loads((ROOT/'F031_D04_SOURCE_CHUNKS.json').read_text())['chunks']}
 ds=list(read(DEMAND));assert digest(ds)=='888e8d57dab58c2ae25bfd6d0c8eab4d9e86b97043ebe983bdce26e56bcc3819'
 cap=json.load(gzip.open(CAP,'rt'));assert cap['trial2_sha256']==sha(TRIAL)
 pieces=collections.defaultdict(list)
 for r in cap['rows']:pieces[r['leaf']].append(r)
 for v in pieces.values():v.sort(key=lambda r:(r['piece'],r['subpiece']))
 geom=collections.defaultdict(list)
 for r in read(ROOT/'F031_V3_PIECE_LOCAL.jsonl.gz'):geom[int(r['row'].split('.')[-1])].append(r['geometry'])
 census={r['dfs']:r for r in read(ROOT/'F031_N02_ROW_CHARGES.jsonl.gz')}
 rows={}
 for i in range(18,11308):
  x=raw[order[i]];rr=pieces[order[i]];c=census[i]
  assert x[:4]==c['xy'] and str(x[4])==c['upper_Q80'] and len(rr)==c['piece_count']==len(geom[i]),i
  for j,(p,g) in enumerate(zip(rr,geom[i])):
   assert [F(z) for z in p['rect'][:4]]==[F(v,805306368000) for v in x[:4]],(i,j,'bounds')
   assert (F(p['rect'][4]),F(p['rect'][5]),list(map(F,p['plane'])),p['witness'])==(F(g['start']),F(g['stop']),list(map(F,g['plane'])),g['witness'].removeprefix('tent.')),(i,j,'geometry')
  rows[i]=(x,rr)
 assert sum(len(v[1]) for v in rows.values())==91161
 assert sum(int(v[0][4]) for v in rows.values())==144428569432343675334761
 a.out.mkdir(parents=True,exist_ok=True)
 selected=set(tuple(map(int,x.split(':'))) for x in a.batch)
 assert selected<=set((d['chunk'],d['batch']) for d in ds)
 split_numeric=set(tuple(map(int,x.split(':'))) for x in a.split_numeric)
 assert split_numeric<=selected
 T={r['i']:r['value'] for r in read(ROOT/'F031_D04_TABLE_NODES.jsonl.gz')}
 A={r['n']:r['value'] for r in read(ROOT/'F031_D04_PREFIX_VALUES.jsonl.gz')}
 L={r['q']:r['value'] for r in read(ROOT/'F031_V3_LOG_QUERIES.jsonl.gz')}
 plan=[]
 for d in ds:
  c,j=d['chunk'],d['batch']; lo,hi=d['lo'],d['hi']; offset=chunks[c]['drop']+8*j
  assert lo==chunks[c]['start_dfs']+8*j and hi-lo==d['rows']
  assert sum(int(rows[i][0][4]) for i in range(lo,hi))==int(d['charge'])
  mod=f'V31Batch{c}_{j:03}'; rec=dict(module=mod,chunk=c,batch=j,source_slice=f'(rows_{c}.drop {offset}).take {hi-lo}',rows=d['rows'],charge=d['charge'],demand_sha256=d['demand_sha256'],table_tiles=sorted(int(k) for k in d['table_owners'] if k!='initial'),prefix_tiles=sorted(map(int,d['prefix_owners'])),base_keys=d['table_owners'].get('initial',[]))
  plan.append(rec)
  if (c,j) not in selected:continue
  ns='F031'+mod
  s=['import DirectProviderCore','import SourceBinding','import GuardedReaderBinding','import CanonicalRootContract','import ImbalancedChen.P4AOriginalCompactConcretePartition','open ImbalancedChen','open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast','open P2OriginalCompactPrimitive2DCheckedRows P2OriginalCompactPrimitive2DQuery','open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf','open P2OriginalCompactOriginalCertificateAcceptance','open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition','open Certificates.P2HistoricQ80DefectLookup','open F031V31',f'namespace {ns}']
  es=[]
  for i in range(lo,hi):
   x,rr=rows[i]; ps=[]
   for p in rr:
    w=p['witness']; w='.'+w if w in ('base','above') else '.tent .'+w
    ps.append('    ⟨'+rat(p['rect'][5])+', ⟨'+', '.join(map(rat,p['plane']))+'⟩, '+w+'⟩')
   es.append('  (⟨'+', '.join(f'({v} : ℤ)' for v in x[:4])+'⟩, ⟨[\n'+',\n'.join(ps)+'\n  ], ('+str(x[4])+' : ℤ)⟩)')
  s+=['def entries : List (Bounds × RowPayload) := [',',\n'.join(es),']',f'def source : List Bounds := {rec["source_slice"]}','def rows : List Row := boundRows toRect entries','def tableValues : List (ℕ × HistoricNode) := [',',\n'.join(f'  ({k}, '+node(T[k] if k>32768 else [0,0,2**80,2**80])+')' for k in d['keys']['T']),']','def prefixValues : List (ℕ × Pair) := [',',\n'.join(f'  ({k}, '+pair(A[k])+')' for k in d['keys']['A']),']','def logs : List (ℚ × I80) := [',',\n'.join('  ('+rat(k)+', '+node(L[k])+')' for k in d['keys']['L']),']','def t : TableProvider := fun i => fetchO i tableValues','def a : PrefixProvider := fun n => fetchO n prefixValues','def l : LogProvider := logCatalog logs','theorem source_checked : sourceCheck entries source=true := by decide +kernel','theorem source_bound : rows.map Row.rect=source.map toRect := sourceCheck_sound toRect entries source source_checked',f'theorem sum_checked : (rows.map Row.upper).sum=({d["charge"]} : ℤ) := by decide +kernel','theorem logs_checked : logs.all (fun e => checkLog e.1 e.2)=true := by decide +kernel','theorem geometry_checked : rows.all (geometryCheck l)=true := by decide +kernel','theorem numeric_checked : rows.all (numericCheck (directIntegral t a) l)=true := by decide +kernel',
  'theorem groupFromCanonicalReaders (ct : ℕ → Array HistoricNode) (ca : ℕ → Array Pair)',
  '    (hc : CanonicalInputs ct ca)',
  '    (ht : ∀ e ∈ tableValues, e.1 ≤ 196608 ∧ tileReader ct e.1=e.2)',
  '    (ha : ∀ e ∈ prefixValues, e.1 ≤ 163840 ∧ prefixReader ca e.1=e.2) :',
  f'    GroupFacts rows (source.map toRect) ({d["charge"]} : ℤ) := by',
  '  obtain ⟨hT,hA⟩ := hc.readers',
  '  exact groupFromProviders (directIntegral t a)',
  '    (directIntegral_sound t (tableCatalog_sound (tileReader ct) hT tableValues ht)',
  '      a (prefixCatalog_sound (prefixReader ca) hA prefixValues ha))',
  '    l (logCatalog_sound logs logs_checked) rows _ _ source_bound geometry_checked numeric_checked sum_checked',
  f'end {ns}',*[f'#print axioms {ns}.{x}' for x in ['source_checked','source_bound','sum_checked','logs_checked','geometry_checked','numeric_checked','groupFromCanonicalReaders']]]
  if (c,j) in split_numeric:
   target='theorem numeric_checked : rows.all (numericCheck (directIntegral t a) l)=true := by decide +kernel'
   ix=s.index(target)
   parts=[]
   for k in range(hi-lo):
    parts += [f'def rowPart{k} : List Row := (rows.drop {k}).take 1',f'theorem numeric_part{k} : rowPart{k}.all (numericCheck (directIntegral t a) l)=true := by decide +kernel']
   parts += ['theorem numeric_parts_identity : '+ ' ++ '.join('rowPart'+str(k) for k in range(hi-lo))+' = rows := by rfl','theorem numeric_checked : rows.all (numericCheck (directIntegral t a) l)=true := by','  rw [← numeric_parts_identity]','  simp only [List.all_append, '+', '.join('numeric_part'+str(k) for k in range(hi-lo))+', Bool.and_self]']
   s[ix:ix+1]=parts
  (a.out/(mod+'.lean')).write_text('\n'.join(s)+'\n')
 assert len(plan)==1426
 (a.out/'BATCH_PLAN.json').write_text(json.dumps(plan,separators=(',',':'))+'\n')
 print(json.dumps(dict(status='HOST_PAYLOAD_AND_PLAN_PASS_NOT_LEAN_PROOF',rows=len(rows),pieces=91161,batches=len(plan),charge='144428569432343675334761',plan_sha256=digest(plan),emitted=sorted(selected)),indent=2))
if __name__=='__main__': main()
