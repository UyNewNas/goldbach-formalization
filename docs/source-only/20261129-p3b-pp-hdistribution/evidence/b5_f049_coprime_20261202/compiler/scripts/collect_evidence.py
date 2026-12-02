from pathlib import Path
import base64
import gzip
import hashlib
import json

stage = Path(__file__).resolve().parents[1]
names = ['HalfProductGeometry','RealHalfProductSource','RealHalfProductMass',
         'RealHalfProductMassSplit','RealHalfProductMassSuppliers',
         'RealHalfProductMassEndpoint','PowerErrorBudget','TotientReciprocalBudget',
         'P3BActualCoprimeMeanCorrection','P3BActualCoprimeMeanCorrectionTerminal']
manifest=json.loads((stage/'input_manifest.json').read_text())
source_map={**manifest['target_sources'],**manifest['coprime_existing_suppliers']}

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def git_blob(path):
    data=Path(path).read_bytes()
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()

bindings=[]
for name in names:
    module='ImbalancedChen.'+name
    src=stage/'ImbalancedChen'/(name+'.lean')
    obj=stage/'lib/ImbalancedChen'/(name+'.olean')
    assert src.is_file() and obj.is_file() and not obj.is_symlink()
    suffixes=[p for p in obj.parent.glob(obj.name+'*') if p.is_file()]
    repository_path=source_map.get(module,{}).get('path')
    if name=='RealHalfProductMassEndpoint':
        repository_path='ImbalancedChen/'+name+'.lean'
    elif name.startswith('P3BActualCoprimeMeanCorrection'):
        repository_path='docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/'+name+'.lean'
    bindings.append({'module':module,'repository_path':repository_path,
                     'source':str(src),'source_sha256':sha(src),'source_git_blob':git_blob(src),
                     'objects':[{'path':str(p),'resolved_path':str(p.resolve()),
                                 'sha256':sha(p),'bytes':p.stat().st_size,
                                 'is_symlink':p.is_symlink()} for p in suffixes]})
(stage/'source_object_bindings.json').write_text(json.dumps(bindings,indent=2)+'\n')

namespace=[]
for p in sorted((stage/'lib/ImbalancedChen').rglob('*.olean')):
    namespace.append({'path':str(p),'resolved_path':str(p.resolve()),
                      'is_symlink':p.is_symlink(),'bytes':p.stat().st_size,'sha256':sha(p)})
(stage/'final_project_namespace_objects.json').write_text(json.dumps(namespace,indent=2)+'\n')

externals=[]
paths=(stage/'ordered_lean_path.txt').read_text().strip().split(':')
for module in ['AnalyticNumberTheory.PrimeDistribution.PrimeNumberTheorem',
               'MathlibNt.SieveTheory.Arithmetic.MertensTheorem']:
    for root in paths:
        p=Path(root)/(module.replace('.','/')+'.olean')
        if p.is_file():
            externals.append({'module':module,'path':str(p),'resolved_path':str(p.resolve()),
                              'sha256':sha(p),'bytes':p.stat().st_size,
                              'status':'Reused approved pinned dependency object; not rebuilt or independently replayed in B5'})
            break
    else:raise AssertionError(module)
(stage/'external_input_objects.json').write_text(json.dumps(externals,indent=2)+'\n')

files={}
for p in sorted(stage.rglob('*')):
    if not p.is_file():continue
    rel=p.relative_to(stage)
    if rel.parts[0] in ['lib','ImbalancedChen']:continue
    if p.suffix not in ['.json','.log','.py','.lean','.txt']:continue
    if p.name.startswith('evidence_bundle'):continue
    files[str(rel)]=p.read_text()
data=json.dumps(files,ensure_ascii=False).encode()
packed=gzip.compress(data,mtime=0)
encoded=base64.b64encode(packed)
(stage/'evidence_bundle.b64').write_bytes(encoded)
meta={'files':len(files),'json_bytes':len(data),'gzip_bytes':len(packed),
      'base64_bytes':len(encoded),'json_sha256':hashlib.sha256(data).hexdigest(),
      'gzip_sha256':hashlib.sha256(packed).hexdigest(),
      'base64_sha256':hashlib.sha256(encoded).hexdigest()}
(stage/'evidence_bundle_metadata.json').write_text(json.dumps(meta,indent=2)+'\n')
print(json.dumps(meta))
