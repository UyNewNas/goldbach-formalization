from pathlib import Path
import os,json,gzip,hashlib,subprocess,time,re,shutil,sys
d=Path.cwd();a=d/'affine-cut-20261206';l=d/'logs/round-affine-cont';u=a/'lib'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
w=json.load(gzip.open('w_bridge_dependency_cut.json.gz'))['remaining_builds']
env=dict(os.environ,LEAN_PATH=(a/'lean-path.txt').read_text().strip());paths=[Path(x) for x in env['LEAN_PATH'].split(':')]
def obj(m):
 rel=Path(m.replace('.','/')+'.olean');return next((r/rel for r in paths if (r/rel).is_file()),None)
n=sys.argv[1];m='ImbalancedChen.'+n;src=l/(n+'.original.lean');s=a/'src/ImbalancedChen'/(n+'.lean');o=u/'ImbalancedChen'/(n+'.olean')
expected=w[m]['source_sha256'];assert sha(src)==expected,(m,sha(src),expected)
if o.exists():raise SystemExit('Existing object; no overwrite: '+m)
if s.exists():assert sha(s)==expected,m
else:shutil.copy2(src,s)
imports=w[m]['imports'];assert re.findall(r'^import\s+([\w.]+)',s.read_text(),re.M)==imports
bindings=[{'module':k,'path':str(obj(k)),'object_sha256':sha(obj(k))} for k in imports]
audit=l/(n+'.audit.lean');ns='ImbalancedChen.P5Z.'+n.removeprefix('P5Z')+'.'
template=(d/'logs/round-wall-unified/knot-batch02/ImbalancedChen.P5ZU11OriginalLastPair.audit.lean').read_text()
audit.write_text(template.replace('ImbalancedChen.P5ZU11OriginalLastPair',m)+'\nset_option pp.proofs false\n'+''.join('#print '+ns+k+'\n#print axioms '+ns+k+'\n' for k in sys.argv[2:]))
rows=[]
for stage,cmd in [('compile',['lean','-j1','--root='+str(a/'src'),'-o',str(o),'-i',str(o.with_suffix('.ilean')),str(s)]),('audit',['lean','-j1','-DwarningAsError=true',str(audit)]),('kernel',['leanchecker','--verbose',m])]:
 log=l/(n+'.'+stage+'.log');t=time.monotonic()
 with log.open('w') as f:r=subprocess.run(cmd,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=45)
 row={'module':m,'stage':stage,'exit':r.returncode,'seconds':round(time.monotonic()-t,3),'source_sha256':sha(s),'object_sha256':sha(o) if o.is_file() else None,'direct_imports':bindings,'command':cmd,'log':str(log.relative_to(d)),'log_sha256':sha(log)}
 rows.append(row);(l/(n+'.receipts.json')).write_text(json.dumps(rows,indent=2)+'\n')
 print(json.dumps({k:row[k] for k in ['module','stage','exit','seconds','source_sha256','object_sha256']}),flush=True)
 if r.returncode or stage=='audit':print(log.read_text()[-10000:],flush=True)
 if r.returncode:raise SystemExit(r.returncode)
