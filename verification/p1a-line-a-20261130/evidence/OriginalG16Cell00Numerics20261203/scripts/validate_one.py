from pathlib import Path
import os,json,hashlib,subprocess,time,sys
root=Path('/workspace/p1a-g16-cell00-20261203')
mod=sys.argv[1];attempt=sys.argv[2]
source=root/'src/ImbalancedChen'/(mod+'.lean')
ctx=json.loads((root/'CONTEXT.json').read_text())
env=os.environ.copy();env['LEAN_PATH']=':'.join(ctx['LEAN_PATH'])
results=[]
argv=[ctx['lean'],'-DmaxRecDepth=100000','-DmaxHeartbeats=4000000','-DmaxErrors=5','-DwarningAsError=true','-o',str(root/'lib/ImbalancedChen'/(mod+'.olean')),'ImbalancedChen/'+mod+'.lean']
for phase,args in [('normal',argv),('kernel',[ctx['checker'],'--verbose','ImbalancedChen.'+mod])]:
 logpath=root/'evidence'/(mod+'.attempt'+attempt+'.'+phase+'.log');start=time.monotonic()
 try:
  with logpath.open('w') as log:
   p=subprocess.run(args,cwd=root/'src',env=env,stdout=log,stderr=subprocess.STDOUT,timeout=180)
  code=p.returncode
 except subprocess.TimeoutExpired: code=124
 r={'module':mod,'phase':phase,'argv':args,'cwd':str(root/'src'),'exit_code':code,'wall_seconds':time.monotonic()-start,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'log':str(logpath)}
 if code==0:
  obj=root/'lib/ImbalancedChen'/(mod+'.olean')
  r['object_sha256']=hashlib.sha256(obj.read_bytes()).hexdigest()
  r['object_bytes']=obj.stat().st_size
 results.append(r);(root/'evidence'/('NUMERIC_ATTEMPT'+attempt+'.json')).write_text(json.dumps(results,indent=2)+'\n')
 print(json.dumps(r),flush=True);print(logpath.read_text()[:22000],flush=True)
 if code: raise SystemExit(code)
