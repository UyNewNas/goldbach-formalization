from pathlib import Path
import base64,hashlib,json,os,subprocess,tempfile
prior=Path('/workspace/f031-original-certificate-20261209.g1uajzoq')
identity_bytes=(prior/'IMPORT_IDENTITY.json').read_bytes()
identity=json.loads(identity_bytes)
assert identity['count']==len(identity['project_objects'])==98
compiler=subprocess.check_output(['/opt/lean/bin/lean','--version'],text=True).strip()
assert '4.33.0-rc1' in compiler and '62eed1db4d67327ec8120be05f1a1b0847d74561' in compiler
versions={}
for name,expected in [('mathlib','e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'),('goldbach','09b97db5764ade1246bfb77206baa1b124760958')]:
 actual=subprocess.check_output(['git','-C','/workspace/goldbach-line-a/.lake/packages/'+name,'rev-parse','HEAD'],text=True).strip()
 assert actual==expected
 versions[name]=actual
root=Path(tempfile.mkdtemp(prefix='f031-original-basecost-20261209.',dir='/workspace'))
for name in ['src/ImbalancedChen','lib/ImbalancedChen','metrics','tools']:(root/name).mkdir(parents=True)
objects=[]
for item in identity['project_objects']:
 source=Path(item['resolved']);b=source.read_bytes()
 assert len(b)==item['bytes'] and hashlib.sha256(b).hexdigest()==item['sha256'],item['module']
 target=(root/'lib'/Path(*item['module'].split('.'))).with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True);target.symlink_to(source)
 objects.append({**item,'path':str(target),'new_this_round':False,'prior_round_pin_match':True})
extra=['/workspace/g19-runtime/lib','/workspace/a-f035-actual-compiler-reserve-20261206/lib','/workspace/f031-leaf0-assembly-20261208.1w7z4nq1/lib']
lean_path=[str(root/'lib')]+identity['ordered_lean_path']+extra
(root/'lean-path.txt').write_text(':'.join(lean_path)+'\n')
for name in ['lean-toolchain','lakefile.toml','lake-manifest.json','tools/lean_cache.py','tools/lean_cache_imports.lean','run_modules.py']:(root/name).write_bytes((prior/name).read_bytes())
for name,value in SOURCE_PAYLOAD.items():
 target=root/'src'/name;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(base64.b64decode(value))
(root/'PRIOR_IMPORT_BINDING.json').write_text(json.dumps({'prior_workroot':str(prior),'prior_import_identity_sha256':hashlib.sha256(identity_bytes).hexdigest(),'source_parent_commit':'aeb159bad4f4db2824344c70b56a11de919b8362','count':len(objects),'objects':objects,'pin_mismatches':[],'ordered_lean_path':lean_path},indent=2)+'\n')
boundary='ImbalancedChen.ActualUpperDensityAssembly';rel=Path(*boundary.split('.')).with_suffix('.olean')
resolved=next((Path(p)/rel for p in lean_path if (Path(p)/rel).is_file()),None);assert resolved is not None
boundary_hash=hashlib.sha256(resolved.read_bytes()).hexdigest()
assert boundary_hash=='ba9e037fa16dfb9e27ae88171f13e913cf100705061f8a6e33e6134fdea32c56',boundary_hash
setup={'workroot':str(root),'prior_workroot':str(prior),'source_parent_commit':'aeb159bad4f4db2824344c70b56a11de919b8362','old_compact_objects_verified':98,'old_compact_objects_rebuilt':0,'historical_sources_to_restore':7,'compiler':compiler,'versions':versions,'new_boundary_object':{'module':boundary,'path':str(resolved),'resolved':str(resolved.resolve()),'sha256':boundary_hash},'sources':[{'path':k,'sha256':hashlib.sha256(base64.b64decode(v)).hexdigest()} for k,v in SOURCE_PAYLOAD.items()]}
(root/'SETUP.json').write_text(json.dumps(setup,indent=2)+'\n')
print(json.dumps(setup),flush=True)
