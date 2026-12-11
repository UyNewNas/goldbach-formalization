"""F031 V3.1 compact batch-to-chunk adapter generator. Design only."""
import argparse,json,pathlib,re,hashlib
def emit(n):
 m=n['id'];ns='F031'+m;out=ns+'Accepted'
 assert re.fullmatch(r'V31Batch\d+_\d+',m)
 s=[f'import {m}','import V31CanonicalInputs','import CompactGuardedCatalog',
 'open ImbalancedChen','open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast',
 'open P2OriginalCompactPrimitive2DCheckedRows',
 'open P2OriginalCompactPrimitive2DCap P2OriginalCompactPrimitive2DLeaf',
 'open P2OriginalCompactOriginalCertificateAcceptance','open P4AOriginalCompactIntegerPartition',
 'open F031V31 F031V31Canonical',f'namespace {out}',
 f'theorem tableChecked : {ns}.tableValues.all (tableKeyGuarded canonicalT)=true := by decide +kernel',
 f'theorem prefixChecked : {ns}.prefixValues.all (prefixKeyGuarded canonicalA)=true := by decide +kernel',
 f'theorem facts : GroupFacts {ns}.rows ({ns}.source.map toRect) ({n["charge"]} : ℤ) :=',
 f'  {ns}.groupFromCanonicalReaders canonicalT canonicalA canonicalInputs',
 f'    (tableCatalogGuarded_sound canonicalT _ tableChecked)',
 f'    (prefixCatalogGuarded_sound canonicalA canonicalInputs.boundary _ prefixChecked)',
 f'end {out}',f'#print axioms {out}.tableChecked',f'#print axioms {out}.prefixChecked',f'#print axioms {out}.facts','']
 return '\n'.join(s)
def main():
 p=argparse.ArgumentParser();p.add_argument('--dag',type=pathlib.Path,required=True);p.add_argument('--out',type=pathlib.Path,required=True);p.add_argument('--emit-all',action='store_true');p.add_argument('--batch',action='append',default=[]);a=p.parse_args()
 nodes=json.loads(a.dag.read_text())['nodes'];b=[n for n in nodes if re.fullmatch(r'V31Batch\d+_\d+',n['id'])]
 assert len(b)==1426
 selected=set(a.batch);assert selected<=set(n['id'] for n in b)
 a.out.mkdir(parents=True,exist_ok=True);man=[]
 for n in b:
  m=n['id']+'Accepted';s=emit(n)
  man.append(dict(module=m,sha256=hashlib.sha256(s.encode()).hexdigest(),deps=[n['id'],'V31CanonicalInputs','CompactGuardedCatalog'],charge=n['charge'],conclusion=n['id']+'_GroupFacts'))
  if a.emit_all or n['id'] in selected:(a.out/(m+'.lean')).write_text(s)
 (a.out/'ADAPTER_EMISSION_MANIFEST.json').write_text(json.dumps(man,separators=(',',':'))+'\n')
 print(json.dumps(dict(status='HOST_EMISSION_NOT_LEAN_PROOF',modules=len(man),manifest_sha256=hashlib.sha256(json.dumps(man,sort_keys=True,separators=(',',':')).encode()).hexdigest())))
if __name__=='__main__':main()
