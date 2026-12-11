"""F031 V3.1 deterministic chunk composition; no numeric data or new proof targets."""
import argparse, json, pathlib, hashlib, re
OPEN=['open ImbalancedChen','open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf','open P2OriginalCompactOriginalCertificateAcceptance','open P4AOriginalCompactIntegerPartition P4AOriginalCompactConcretePartition','open F031V31']
def emit(c,probe):
 b=c['batches'];j=c['joins'];cid=c['chunk'];root=c['root'];ns=f'F031V31ChunkProbe{cid}' if probe else 'F031V31Rows'
 s=['import SourceBinding','import ImbalancedChen.P4AOriginalCompactConcretePartition']
 if not probe:s += ['import '+x['id']+'Accepted' for x in b]
 s+=OPEN+[f'namespace {ns}']
 def rect(n):
  off=c['drop']+n['lo']-c['lo']
  return f'(((rows_{cid}.drop {off}).take {n["hi"]-n["lo"]}).map toRect)'
 def rootrect():return f'((rows_{cid}.drop 18).map toRect)' if c['drop'] else f'(rows_{cid}.map toRect)'
 def suf(n):return n['id'].replace('V31','')
 names={}
 if probe:
  s+=['structure Inputs where']
  for n in b:
   k=suf(n)
   s+=[f'  xs{k} : List Row',f'  f{k} : GroupFacts xs{k} {rect(n)} ({n["charge"]} : ℤ)']
   names[n['id']]=(f'h.xs{k}',f'h.f{k}',n)
 else:
  for n in b:names[n['id']]=(f'F031{n["id"]}.rows',f'F031{n["id"]}Accepted.facts',n)
 arg=' (h : Inputs)' if probe else '';call=' h' if probe else ''
 for n in j:
  k=suf(n);l,r=[names[d] for d in n['deps']]
  assert l[2]['hi']==r[2]['lo'] and n['lo']==l[2]['lo'] and n['hi']==r[2]['hi']
  assert int(l[2]['charge'])+int(r[2]['charge'])==int(n['charge'])
  s += [f'def xs{k}{arg} : List Row := {l[0]} ++ {r[0]}',
        f'theorem source{k} : {rect(l[2])} ++ {rect(r[2])} = {rect(n)} := by rfl',
        f'theorem facts{k}{arg} : GroupFacts (xs{k}{call}) {rect(n)} ({n["charge"]} : ℤ) :=',
        f'  groupTransport _ _ _ _ _ (groupAppend {l[0]} {r[0]} _ _ ({l[2]["charge"]} : ℤ) ({r[2]["charge"]} : ℤ) {l[1]} {r[1]})',
        f'    source{k} (by decide +kernel)']
  names[n['id']]=(f'(xs{k}{call})',f'(facts{k}{call})',n)
 x,f,n=names[root['deps'][0]]
 assert n['lo']==c['lo'] and n['hi']==c['hi'] and n['charge']==root['charge']
 s += [f'def xs{cid}{arg} : List Row := {x}',f'theorem sourceRoot{cid} : {rect(n)} = {rootrect()} := by rfl',f'theorem facts{cid}{arg} : GroupFacts (xs{cid}{call}) {rootrect()} ({root["charge"]} : ℤ) :=',f'  groupTransport _ _ _ _ _ {f} sourceRoot{cid} rfl',f'end {ns}',f'#print axioms {ns}.facts{cid}','']
 return '\n'.join(s)
def main():
 p=argparse.ArgumentParser();p.add_argument('--dag',type=pathlib.Path,required=True);p.add_argument('--out',type=pathlib.Path,required=True);p.add_argument('--probe',action='append',type=int,default=[]);p.add_argument('--emit-all',action='store_true');a=p.parse_args()
 raw=json.loads(a.dag.read_text())
 if isinstance(raw,dict):
  nodes=raw['nodes']; plan=[]
  for c in nodes:
   if not re.fullmatch(r'V31RowChunk\d+',c['id']):continue
   cid=int(c['id'][11:]);b=[n for n in nodes if re.fullmatch(r'V31Batch'+str(cid)+r'_\d+',n['id'])];j=[n for n in nodes if n['id'].startswith(f'V31Chunk{cid}_J')]
   plan.append(dict(chunk=cid,drop=18 if cid==229 else 0,lo=c['lo'],hi=c['hi'],batches=b,joins=j,root=c))
 else:plan=raw
 assert len(plan)==61 and sum(len(c['batches']) for c in plan)==1426 and sum(len(c['joins']) for c in plan)==1365
 assert sum(int(c['root']['charge']) for c in plan)==144428569432343675334761
 a.out.mkdir(parents=True,exist_ok=True);manifest=[]
 for c in plan:
  cid=c['chunk'];s=emit(c,False);n=f'V31RowChunk{cid}'
  manifest.append(dict(module=n,sha256=hashlib.sha256(s.encode()).hexdigest(),batches=len(c['batches']),joins=len(c['joins']),deps=[x['id']+'Accepted' for x in c['batches']],charge=c['root']['charge']))
  if a.emit_all:(a.out/(n+'.lean')).write_text(s)
  if cid in a.probe:(a.out/f'ChunkProbe{cid}.lean').write_text(emit(c,True))
 (a.out/'CHUNK_EMISSION_MANIFEST.json').write_text(json.dumps(manifest,separators=(',',':'))+'\n')
 print(json.dumps(dict(status='HOST_EMISSION_NOT_LEAN_PROOF',chunks=61,batches=1426,joins=1365,manifest_sha256=hashlib.sha256(json.dumps(manifest,sort_keys=True,separators=(',',':')).encode()).hexdigest(),probes=a.probe)))
if __name__=='__main__':main()
