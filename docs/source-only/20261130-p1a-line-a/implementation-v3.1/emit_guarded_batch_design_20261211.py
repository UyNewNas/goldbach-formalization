"""Emit guarded bindings from the frozen exact demand records, no copied numeric values."""
import argparse, gzip, json, hashlib, pathlib
def digest(x): return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()
def emit(d):
 c,j=d['chunk'],d['batch'];mod=f'V31Batch{c}_{j:03}';ns='F031'+mod;name=mod+'Guarded';gns=ns+'Guarded'
 s=[f'import {mod}','import GuardedReaderBinding','import CanonicalRootContract','open ImbalancedChen','open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast','open P2OriginalCompactPrimitive2DCheckedRows','open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf','open P2OriginalCompactOriginalCertificateAcceptance','open F031V31',f'namespace {gns}']
 counts={}
 for kind in ['T','A']:
  isT=kind=='T';typ='HistoricNode' if isT else 'Pair';canon='ct' if isT else 'ca';cat='tableValues' if isT else 'prefixValues';reader='tileReader' if isT else 'prefixReader';guard='tableReadGuarded' if isT else 'prefixReadGuarded';keyfn='tableKeys' if isT else 'prefixKeys';bindfn='tableKeys_guarded_bound' if isT else 'prefixKeys_guarded_bound';chk='TableChecks' if isT else 'PrefixChecks'
  keys=d['keys'][kind];assert keys==sorted(set(keys)) and keys
  pred=f'(fun e : ℕ × {typ} => e.1 ≤ {196608 if isT else 163840} ∧ {reader} {canon} e.1=e.2)'
  groups=[]
  for i,k in enumerate(keys):
   b='base' if isT and k<=32768 else (k-32769)//128 if isT else min(k//128,1279)
   origin=0 if b=='base' else (32769+128*b if isT else 128*b)
   assert b=='base' or 0<=b<1280
   if not groups or groups[-1]['b']!=b:groups.append(dict(b=b,origin=origin,start=i,keys=[]))
   groups[-1]['keys'].append(k)
  assert [k for g in groups for k in g['keys']]==keys
  counts[kind]=len(groups)
  for g in groups:
   b=g['b'];n='base' if b=='base' else f'{b:04}';g['name']=n
   src=f'(({ns}.{cat}.drop {g["start"]}).take {len(g["keys"])})'
   s += [f'def local{kind}{n} : List (ℕ × {typ}) := {src}'+('' if b=='base' else f'.map (fun e => (e.1 - {g["origin"]}, e.2))'),f'def keys{kind}{n} : List (ℕ × {typ}) := '+(f'local{kind}{n}' if b=='base' else f'{keyfn} {b} local{kind}{n}')]
  s += [f'structure {chk} ({canon} : ℕ → Array {typ}) : Prop where']
  for g in groups:
   b,n=g['b'],g['name'];s += [f'  c{n} : (local{kind}{n}).all '+('baseTableReadGuarded' if b=='base' else f'({guard} ({canon} {b}))')+'=true']
  args=f'({canon} : ℕ → Array {typ})'+('' if isT else ' (hJoin : ∀ b, b+1 < 1280 → PrefixBoundary ca b)')+f' (checks : {chk} {canon})'
  call=canon+('' if isT else ' hJoin')+' checks'
  for g in groups:
   b,n=g['b'],g['name'];s += [f'theorem bound{kind}{n} {args} :',f'    ∀ e ∈ keys{kind}{n}, {pred} e := '+('by' if b=='base' else '')]
   if b=='base':
    s += ['  intro e he',f'  exact baseTableReadGuarded_sound ct e ((List.all_eq_true.mp checks.c{n}) e he)']
   else:s += [f'  {bindfn} {canon}'+('' if isT else ' hJoin')+f' {b} (by decide) ({canon} {b}) rfl local{kind}{n} checks.c{n}']
  ix=0
  def join(gs):
   nonlocal ix
   if len(gs)==1:return gs[0]['name']
   m=len(gs)//2;l=join(gs[:m]);r=join(gs[m:]);ix+=1;n=f'j{ix:03}'
   s.extend([f'def keys{kind}{n} : List (ℕ × {typ}) := keys{kind}{l} ++ keys{kind}{r}',f'theorem bound{kind}{n} {args} :',f'    ∀ e ∈ keys{kind}{n}, {pred} e :=',f'  memFacts_append {pred} keys{kind}{l} keys{kind}{r}',f'    (bound{kind}{l} {call}) (bound{kind}{r} {call})'])
   return n
  root=join(groups)
  s += [f'theorem {kind}CatalogIdentity : keys{kind}{root} = {ns}.{cat} := by decide +kernel',f'theorem {kind}Bound {args} :',f'    ∀ e ∈ {ns}.{cat}, {pred} e := by',f'  rw [← {kind}CatalogIdentity]',f'  exact bound{kind}{root} {call}']
 s += ['theorem groupFromCanonicalInputs (ct : ℕ → Array HistoricNode) (ca : ℕ → Array Pair)', '    (hc : CanonicalInputs ct ca) (ht : TableChecks ct) (ha : PrefixChecks ca) :',f'    GroupFacts {ns}.rows ({ns}.source.map P4AOriginalCompactIntegerPartition.toRect) ({d["charge"]} : ℤ) :=',f'  {ns}.groupFromCanonicalReaders ct ca hc (TBound ct ht) (ABound ca hc.boundary ha)',f'end {gns}',*[f'#print axioms {gns}.{n}' for n in ['TCatalogIdentity','ACatalogIdentity','TBound','ABound','groupFromCanonicalInputs']]]
 return name,'\n'.join(s)+'\n',counts
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--demands',type=pathlib.Path,required=True);ap.add_argument('--out',type=pathlib.Path,required=True);ap.add_argument('--batch',action='append',default=[]);a=ap.parse_args()
 with gzip.open(a.demands,'rt') as f: ds=list(map(json.loads,f))
 assert digest(ds)=='888e8d57dab58c2ae25bfd6d0c8eab4d9e86b97043ebe983bdce26e56bcc3819'
 selected=set(tuple(map(int,x.split(':'))) for x in a.batch);assert selected<=set((d['chunk'],d['batch']) for d in ds)
 a.out.mkdir(parents=True,exist_ok=True)
 stats=[]
 for d in ds:
  name,src,counts=emit(d)
  stats.append(dict(module=name,counts=counts,sha256=hashlib.sha256(src.encode()).hexdigest()))
  if (d['chunk'],d['batch']) in selected:(a.out/(name+'.lean')).write_text(src)
 print(json.dumps(dict(status='HOST_GENERATION_NOT_LEAN_PROOF',batches=len(stats),groups=sum(sum(x['counts'].values()) for x in stats),manifest_sha256=digest(stats),selected=sorted(selected)),indent=2))
 (a.out/'GUARDED_EMISSION_MANIFEST.json').write_text(json.dumps(stats,separators=(',',':'))+'\n')
if __name__=='__main__':main()
