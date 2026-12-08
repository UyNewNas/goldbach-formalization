import pathlib,json,hashlib,os,subprocess,sys,time
p=pathlib.Path(__file__).resolve().parent
env=os.environ.copy();env['LEAN_PATH']=(p/'lean-path.txt').read_text().strip()
label=sys.argv[1];modules=sys.argv[2:];phases=[]
for module in modules:
 rel=pathlib.Path(*module.split('.'));src=(p/'src'/rel).with_suffix('.lean');obj=(p/'lib'/rel).with_suffix('.olean')
 for phase in ['strict','kernel']:
  metric=p/'metrics'/(label+'-'+module.replace('.','-')+'-'+phase+'.txt')
  command=['/usr/bin/time','-v','-o',str(metric)]
  if phase=='strict':command+=['/opt/lean/bin/lean','-j1','-M8192','-DwarningAsError=true','-DmaxRecDepth=20000','-DmaxHeartbeats=4000000','--root='+str(p/'src'),'-o',str(obj),str(src)];cwd=p/'src'
  else:command+=['/opt/lean/bin/leanchecker','-v',module];cwd=p/'lib'
  start=time.monotonic();r=subprocess.run(command,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True);elapsed=round(time.monotonic()-start,3)
  log=p/'metrics'/(label+'-'+module.replace('.','-')+'-'+phase+'.log');log.write_text(r.stdout)
  rec={'module':module,'phase':phase,'command':command,'cwd':str(cwd),'exit_code':r.returncode,'seconds':elapsed,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'object_sha256':hashlib.sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None,'object_bytes':obj.stat().st_size if obj.is_file() else 0,'metric_text':metric.read_text() if metric.is_file() else '', 'log':r.stdout}
  phases.append(rec)
  (p/(label+'_VALIDATION.json')).write_text(json.dumps({'label':label,'phases':phases},indent=2)+'\n')
  print(json.dumps({k:rec[k] for k in ['module','phase','exit_code','seconds','object_bytes']}),flush=True)
  if r.returncode:print(r.stdout[-16000:],flush=True);sys.exit(r.returncode if r.returncode>0 else 1)
