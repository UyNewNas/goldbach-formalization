"""F031 V3.1 design runner: fail-closed, single module, explicit probe only.
Production graph/receipt promotion requires a separate approved lock.
No synthetic receipt is accepted; no production invocation by default.
"""
import argparse, hashlib, json, os, pathlib, re, subprocess, tempfile
ALLOW={'propext','Classical.choice','Quot.sound'}
def sha(p):
 h=hashlib.sha256()
 with open(p,'rb') as f:
  for c in iter(lambda:f.read(1048576),b''):h.update(c)
 return h.hexdigest()
def atomic_json(p,v):
 t=p.with_suffix('.tmp');t.write_text(json.dumps(v,sort_keys=True,indent=2)+'\n');t.replace(p)
def verify_files(items):
 for f,h in items.items():
  p=pathlib.Path(f)
  if not p.is_absolute() or not p.is_file() or sha(p)!=h:raise RuntimeError('identity mismatch: '+f)
def run(cmd,cwd,env,log,timeout):
 try:
  with log.open('wb') as f:r=subprocess.run(cmd,cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=timeout)
  return r.returncode
 except subprocess.TimeoutExpired:return 124
def axioms(log,names):
 s=log.read_text(errors='strict');out={}
 for n in names:
  pat=r"^'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*$"
  m=list(re.finditer(pat,s,re.M))
  if len(m)!=1:raise RuntimeError('missing or ambiguous axioms: '+n)
  vals=set(x.strip() for x in (m[0].group(1) or '').split(',') if x.strip())
  if not vals<=ALLOW:raise RuntimeError('forbidden axiom: '+n)
  out[n]=sorted(vals)
 return out
def check_spec(spec):
 assert spec['mode']=='DESIGN_PROBE_ONLY'
 m=spec['module'];assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',m)
 assert spec['declarations'] and len(set(spec['declarations']))==len(spec['declarations'])
 assert all(re.fullmatch(r'[A-Za-z][A-Za-z0-9_.]*',x) for x in spec['declarations'])
 src=pathlib.Path(spec['source']);audit=pathlib.Path(spec['audit_source'])
 assert src.name==m+'.lean' and audit.name==m+'Audit.lean'
 assert all(pathlib.Path(spec[k]).is_absolute() for k in ['source','audit_source','lean','leanchecker'])
 assert spec['timeout_seconds']>0
 verify_files({spec['source']:spec['source_sha256'],spec['audit_source']:spec['audit_source_sha256'],spec['lean']:spec['lean_sha256'],spec['leanchecker']:spec['leanchecker_sha256'],**spec['pinned_import_objects']})
 return src,audit
def execute(spec,out):
 src,audit=check_spec(spec);m=spec['module'];out.mkdir(parents=True,exist_ok=False)
 lib=out/'lib';lib.mkdir()
 # Immutable input search path: callers supply separately audited full transitive import lock.
 # Never silently inherit ambient LEAN_PATH.
 env=dict(os.environ,LEAN_PATH=str(lib)+':'+':'.join(spec['lean_path']))
 opts=['-j1','-M'+str(spec['memory_mib']),'-DwarningAsError=true','-DmaxRecDepth=20000','-DmaxHeartbeats=4000000']
 receipt=dict(mode='DESIGN_PROBE_ONLY',module=m,source_sha256=spec['source_sha256'],audit_source_sha256=spec['audit_source_sha256'],imports=spec['pinned_import_objects'],status='FAILED',stages={})
 try:
  for label,path in [(m,src),(m+'Audit',audit)]:
   obj=lib/(label+'.olean');strict=out/(label+'.strict.log');kernel=out/(label+'.kernel.log')
   a=run([spec['lean'],*opts,'--root='+str(path.parent),'-o',str(obj),str(path)],path.parent,env,strict,spec['timeout_seconds'])
   stage={'strict_exit':a,'strict_log_sha256':sha(strict)};receipt['stages'][label]=stage
   if a or not obj.is_file():raise RuntimeError(label+' strict failed')
   b=run([spec['leanchecker'],'-v',label],lib,env,kernel,spec['timeout_seconds'])
   stage.update(kernel_exit=b,kernel_log_sha256=sha(kernel),object_sha256=sha(obj))
   if b:raise RuntimeError(label+' kernel failed')
  receipt['axioms']=axioms(out/(m+'Audit.strict.log'),spec['declarations'])
  check_spec(spec)
  receipt['status']='PROBE_PASS_NOT_PRODUCTION_ACCEPTANCE'
 except Exception as e:receipt['error']=str(e)
 atomic_json(out/'receipt.json',receipt)
 return receipt['status']=='PROBE_PASS_NOT_PRODUCTION_ACCEPTANCE'
def main():
 p=argparse.ArgumentParser();p.add_argument('--spec',type=pathlib.Path,required=True);p.add_argument('--out',type=pathlib.Path,required=True);p.add_argument('--execute-probe',action='store_true');a=p.parse_args()
 s=json.loads(a.spec.read_text());check_spec(s)
 if not a.execute_probe:
  print(json.dumps({'status':'PREFLIGHT_ONLY','module':s['module']}));return
 if not execute(s,a.out.resolve()):raise SystemExit(1)
if __name__=='__main__':main()
