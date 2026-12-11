"""Design generator. Existing frozen literals only; never calculate a recurrence."""
import argparse, gzip, hashlib, json, pathlib, os
ROOT=pathlib.Path(os.environ.get('F031_FROZEN_ROOT','/workspace/f031-atomic-blueprint-20261210'))
PINS={'F031_D04_TABLE_NODES.jsonl.gz':'6c3e5f28501d01faa585b60dcff4d314245bde287c2e436046fcd04bb6f06e70','F031_D04_PREFIX_VALUES.jsonl.gz':'eecd7d63c0ff176b66c128fbc6c409ab7e42db9470681cd5010e789c12ba6a50'}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(fn,k,start,end,width):
 p=ROOT/fn; assert sha(p)==PINS[fn],p
 with gzip.open(p,'rt') as f: records=list(map(json.loads,f))
 assert [r[k] for r in records]==list(range(start,end+1))
 assert all(len(r['value'])==width for r in records)
 return {r[k]:r['value'] for r in records}
def digest(v):return hashlib.sha256(json.dumps(v,sort_keys=True,separators=(',',':')).encode()).hexdigest()
OPEN=['open ImbalancedChen','open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast','open P2OriginalCompactPrimitive2DCheckedRows','open F031V31','namespace F031V31Canonical']
def node(v):return '⟨'+', '.join(v)+'⟩'
def pair(v):return '('+', '.join(v)+')'
def tree(names,lo,hi,stride):
 if hi-lo==1:return names[lo]
 mid=(lo+hi)//2
 return f'(if b < {mid*stride} then {tree(names,lo,mid,stride)} else {tree(names,mid,hi,stride)})'
def data_page(p,T,A,selected=None):
 lo=16*p;hi=lo+16
 s=['import CanonicalRootContract']
 # Historical literal arrays 0..71 are imported by identity rather than copied.
 if lo<72 and (selected is None or any(b in selected for b in range(lo,min(hi,72)))):s+=['import Block0071']
 s+=OPEN
 for b in range(lo,hi):
  if selected is not None and b not in selected:continue
  t=f'T{b:04}';a=f'A{b:04}'
  if b<72:s+=[f'def {t} : Array HistoricNode := F031CheckedRows.rows{b:04}']
  else:s += [f'def {t} : Array HistoricNode := #[',',\n'.join('  '+node(T[32769+128*b+k]) for k in range(128)),']']
  s += [f'def {a} : Array Pair := #[',',\n'.join('  '+pair(A[128*b+k]) for k in range(129)),']']
 for kind,typ in [('T','HistoricNode'),('A','Pair')]:
  names={b:f'{kind}{b:04}' if selected is None or b in selected else '#[]' for b in range(lo,hi)}
  s += [f'def {kind}Page{p:02} (b : ℕ) : Array {typ} :=', '  '+tree(names,lo,hi,1)]
 return '\n'.join(s+['end F031V31Canonical',''])
def dispatch():
 s=[f'import V31CanonicalData{p:02}' for p in range(80)]+OPEN
 for kind,typ in [('T','HistoricNode'),('A','Pair')]:
  names={p:f'{kind}Page{p:02} b' for p in range(80)}
  s += [f'def canonical{kind} (b : ℕ) : Array {typ} :=','  if b < 1280 then '+tree(names,0,80,16)+' else #[]']
 return '\n'.join(s+['end F031V31Canonical',''])
def local_lines(kind,b,A):
 t=f'T{b:04}';a=f'A{b:04}';prev='initial' if b==0 else f'lookup T{b-1:04} 127'
 if kind=='H':
  if b<72:
   reader='(fun _ => initial)' if b==0 else f'F031CheckedRows.reader{b-1:04}'
   return [f'theorem H{b:04} : HistoricalTile canonicalT {b} :=',f'  historicalTile_of_extendRows canonicalT {b} {reader} {t} rfl F031CheckedRows.prefix{b:04}']
  return [f'theorem H{b:04} : HistoricalTile canonicalT {b} := by',f'  apply historicalTile_of_indexFacts canonicalT {b} {t} rfl','  intro k hk','  interval_cases k']+[f'  · exact F031V3Construction.table_{i}' for i in range(32769+128*b,32769+128*(b+1))]
 if kind=='T':
  lag='#[]' if b<128 else f'T{b-128:04}';tail='initial' if b<=128 else f'lookup T{b-129:04} 127'
  return [f'theorem TLocal{b:04} : localCheck {b} {t} ({prev}) {lag} ({tail})=true := by decide +kernel',f'theorem TPass{b:04} : TilePass canonicalT {b} :=',f'  localCheck_bind canonicalT {b} {t} {lag} ({prev}) ({tail}) rfl rfl rfl rfl TLocal{b:04}']
 if kind=='A':
  return [f'theorem ALocal{b:04} : localPrefixCheck {b} {t} ({prev}) {a}=true := by decide +kernel',f'theorem APass{b:04} : PrefixLocalPass canonicalT canonicalA {b} :=',f'  prefixLocal_bind canonicalT canonicalA {b} {t} ({prev}) {a} rfl rfl rfl ALocal{b:04}']
 if kind=='J':
  return [f'theorem J{b:04} : ∃ v : Pair, (canonicalA {b})[128]?=some v ∧ (canonicalA {b+1})[0]?=some v :=',f'  overlap_of_local canonicalA {b} {a} A{b+1:04} {pair(A[128*(b+1)])} rfl rfl (by decide +kernel) (by decide +kernel)']
 if kind in ('TS','AS'):
  k=kind[0];n=128 if k=='T' else 129
  return [f'theorem {kind}{b:04} : (canonical{k} {b}).size={n} := by decide +kernel']
 raise ValueError(kind)
P={'H':'(HistoricalTile canonicalT)','T':'(TilePass canonicalT)','A':'(PrefixLocalPass canonicalT canonicalA)','J':'(fun b => ∃ v : Pair, (canonicalA b)[128]?=some v ∧ (canonicalA (b+1))[0]?=some v)','TS':'(fun b => (canonicalT b).size=128)','AS':'(fun b => (canonicalA b).size=129)'}
def lname(kind,b):return (kind+'Pass' if kind in ('T','A') else kind)+f'{b:04}'
def range_leaf(kind,n,A):
 s=['import V31CanonicalDispatch']
 if kind=='H':s+=['import HistoricalTransport','import TableBatch0098b'] if n['hi']>72 else ['import HistoricalTransport','import Block0071']
 s+=OPEN
 for b in range(n['lo'],n['hi']):s+=local_lines(kind,b,A)
 s+=[f'theorem {n["name"]} : NatRange {P[kind]} {n["lo"]} {n["hi"]} := by','  intro b hlo hhi','  interval_cases b']+[f'  · exact {lname(kind,b)}' for b in range(n['lo'],n['hi'])]
 return '\n'.join(s+['end F031V31Canonical',''])
def range_join(kind,n):
 s=[f'import V31Canonical{n["left"]}',f'import V31Canonical{n["right"]}']+OPEN
 s += [f'theorem {n["name"]} : NatRange {P[kind]} {n["lo"]} {n["hi"]} :=',f'  natRange_join {P[kind]} {n["lo"]} {n["mid"]} {n["hi"]} {n["left"]} {n["right"]}']
 return '\n'.join(s+['end F031V31Canonical',''])
def root(ranges):
 names={r['id']:r['root'] for r in ranges}
 s=[f'import V31Canonical{n}' for n in names.values()]+OPEN
 s+=['theorem zero : (canonicalA 0)[0]?=some (0,0) := by decide +kernel','theorem canonicalInputs : CanonicalInputs canonicalT canonicalA := by','  refine ⟨?_, ?_, '+names['H']+', '+names['T']+', zero, ?_, '+names['A']+'⟩',f'  · intro b hb; exact {names["TS"]} b (Nat.zero_le b) hb',f'  · intro b hb; exact {names["AS"]} b (Nat.zero_le b) hb',f'  · intro b hb; exact {names["J"]} b (Nat.zero_le b) (by omega)','theorem readers := canonicalInputs.readers','end F031V31Canonical','']
 return '\n'.join(s)
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--schedule',type=pathlib.Path,required=True);ap.add_argument('--out',type=pathlib.Path,required=True);ap.add_argument('--emit-all',action='store_true');ap.add_argument('--pilot',action='store_true');a=ap.parse_args()
 assert not(a.emit_all and a.pilot)
 raw=json.loads(a.schedule.read_text());rs=raw['ranges'] if isinstance(raw,dict) else raw
 assert len(rs)==6 and sum(len(r['leaves']) for r in rs)==401 and sum(len(r['joins']) for r in rs)==395
 T=read('F031_D04_TABLE_NODES.jsonl.gz','i',32768,196608,4);A=read('F031_D04_PREFIX_VALUES.jsonl.gz','n',0,163840,2)
 a.out.mkdir(parents=True,exist_ok=True);manifest=[]
 def record(n,s,deps):
  manifest.append(dict(module=n,sha256=hashlib.sha256(s.encode()).hexdigest(),deps=deps))
  if a.emit_all:(a.out/(n+'.lean')).write_text(s)
 for p in range(80):record(f'V31CanonicalData{p:02}',data_page(p,T,A),['CanonicalRootContract']+(['Block0071'] if 16*p<72 else []))
 record('V31CanonicalDispatch',dispatch(),[f'V31CanonicalData{p:02}' for p in range(80)])
 for r in rs:
  k=r['id']
  for n in r['leaves']:record('V31Canonical'+n['name'],range_leaf(k,n,A),['V31CanonicalDispatch']+(['HistoricalTransport','TableBatch0098b' if n['hi']>72 else 'Block0071'] if k=='H' else []))
  for n in r['joins']:record('V31Canonical'+n['name'],range_join(k,n),['V31Canonical'+n['left'],'V31Canonical'+n['right']])
 record('V31CanonicalInputs',root(rs),['V31Canonical'+r['root'] for r in rs])
 assert len(manifest)==878
 (a.out/'CANONICAL_EMISSION_MANIFEST.json').write_text(json.dumps(manifest,separators=(',',':'))+'\n')
 print(json.dumps(dict(status='HOST_EMISSION_NOT_LEAN_PROOF',modules=len(manifest),pages=80,range_leaves=401,range_joins=395,manifest_sha256=digest(manifest)),indent=2))
 if a.pilot:
  # Same 80-page dispatch and same page addressing; unselected data are deliberately empty.
  # This mode is isolated from production; no CanonicalInputs declaration may be emitted.
  selected={0,2,4,5,7,8,126,127,128,1150,1151,1278,1279}
  for p in range(80):(a.out/f'V31CanonicalData{p:02}.lean').write_text(data_page(p,T,A,selected))
  (a.out/'V31CanonicalDispatch.lean').write_text(dispatch())
  s=['import V31CanonicalDispatch','import CompactGuardedCatalog','import V31Batch11304_000']+OPEN
  for k,b in [('TS',127),('AS',128),('T',127),('T',128),('T',1279),('A',127),('A',128),('A',1279),('J',127)]:s+=local_lines(k,b,A)
  s += ['theorem sampleT : F031V31Batch11304_000.tableValues.all (tableKeyGuarded canonicalT)=true := by decide +kernel','theorem sampleA : F031V31Batch11304_000.prefixValues.all (prefixKeyGuarded canonicalA)=true := by decide +kernel','theorem invalidT : (canonicalT 1280).size=0 := by decide +kernel','theorem invalidA : (canonicalA 1280).size=0 := by decide +kernel','end F031V31Canonical','']
  (a.out/'V31CanonicalDispatchPilot.lean').write_text('\n'.join(s))
if __name__=='__main__':main()
