from pathlib import Path
import base64,hashlib,json,subprocess,tempfile

prior=Path('/workspace/f031-original-basecost-20261209.d4sm7i61')
identity_bytes=(prior/'IMPORT_IDENTITY.json').read_bytes()
identity=json.loads(identity_bytes)
assert identity['count']==len(identity['project_objects'])==150
compiler=subprocess.check_output(['/opt/lean/bin/lean','--version'],text=True).strip()
assert '4.33.0-rc1' in compiler and '62eed1db4d67327ec8120be05f1a1b0847d74561' in compiler
versions={}
for name,expected in [('mathlib','e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'),('goldbach','09b97db5764ade1246bfb77206baa1b124760958')]:
 actual=subprocess.check_output(['git','-C','/workspace/goldbach-line-a/.lake/packages/'+name,'rev-parse','HEAD'],text=True).strip()
 assert actual==expected
 versions[name]=actual
root=Path(tempfile.mkdtemp(prefix='f031-original-finite-endpoint-20261209.',dir='/workspace'))
for name in ['src/ImbalancedChen','lib/ImbalancedChen','metrics','tools']:(root/name).mkdir(parents=True)
objects=[]
for item in identity['project_objects']:
 source=Path(item['resolved']);b=source.read_bytes()
 assert len(b)==item['bytes'] and hashlib.sha256(b).hexdigest()==item['sha256'],item['module']
 target=(root/'lib'/Path(*item['module'].split('.'))).with_suffix('.olean')
 target.parent.mkdir(parents=True,exist_ok=True);target.symlink_to(source)
 objects.append({**item,'path':str(target),'new_this_round':False,'prior_round_pin_match':True})
lean_path=[str(root/'lib')]+identity['ordered_lean_path']
(root/'lean-path.txt').write_text(':'.join(lean_path)+'\n')
for name in ['lean-toolchain','lakefile.toml','lake-manifest.json','tools/lean_cache.py','tools/lean_cache_imports.lean','run_modules.py']:
 (root/name).write_bytes((prior/name).read_bytes())
for name,value in SOURCE_PAYLOAD.items():
 target=root/'src'/name;target.parent.mkdir(parents=True,exist_ok=True)
 target.write_bytes(base64.b64decode(value))
(root/'PRIOR_IMPORT_BINDING.json').write_text(json.dumps({'prior_workroot':str(prior),'prior_import_identity_sha256':hashlib.sha256(identity_bytes).hexdigest(),'source_parent_commit':'1ecde459cc9010d9805af755cd9dac0f14b52e56','count':len(objects),'objects':objects,'pin_mismatches':[],'ordered_lean_path':lean_path},indent=2)+'\n')
setup={'workroot':str(root),'prior_workroot':str(prior),'source_parent_commit':'1ecde459cc9010d9805af755cd9dac0f14b52e56','prior_project_imports_verified':150,'prior_objects_rebuilt':0,'compiler':compiler,'versions':versions,'sources':[{'path':k,'sha256':hashlib.sha256(base64.b64decode(v)).hexdigest()} for k,v in SOURCE_PAYLOAD.items()]}
(root/'SETUP.json').write_text(json.dumps(setup,indent=2)+'\n')
print(json.dumps(setup),flush=True)
