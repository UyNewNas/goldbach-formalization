"""Stage exact frozen root-consumer module for production, not final root proof."""
import pathlib,hashlib,json,subprocess,os,re
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
A=P/'audit';S=P/'src';L=P/'lib';R=P/'receipts'
def sha(f):
 h=hashlib.sha256()
 with f.open('rb') as s:
  for b in iter(lambda:s.read(2**20),b''):h.update(b)
 return h.hexdigest()
def req(v,msg):
 if not v:raise RuntimeError(msg)
def run(cmd,cwd,env,log):
 with log.open('wb') as f:r=subprocess.run(cmd,cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=240)
 req(r.returncode==0,str(log)+'\n'+log.read_text(errors='replace')[-4000:])
def observe(path,label):
 f=A/(label+'.lean');log=A/(label+'.log')
 f.write_text('import GroupCore\nimport ImbalancedChen.P4AOriginalCertificateFiniteEndpoint\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  for m in env.header.moduleNames do\n    let p ← Lean.findOLean m\n    IO.println s!"F031_IMPORT\\t{m}\\t{p}"\n')
 run(['/opt/lean/bin/lean','-j1','-M8500','-DwarningAsError=true',f.name],A,dict(os.environ,LEAN_PATH=path),log)
 return {l.split('\t')[1]:pathlib.Path(l.split('\t')[2]).resolve() for l in log.read_text().splitlines() if l.startswith('F031_IMPORT\t')}
def main():
 base=json.loads((A/'LOCKED_IMPORTS.json').read_text());extra=json.loads((A/'HISTORICAL_EXTENSION_LOCK.json').read_text())
 known={**base,**extra}
 paths=['/workspace/f031-v31-allchunk-emitter.BZAVmK/lib','/workspace/f031-v31-canonical-validation.7dIsFT/lib','/workspace/f031-atomic-blueprint-20261210/implementation-v3.1/n-generic/lib',str(P/'historical-combined-imports')]
 observed=observe(':'.join(paths),'RootConsumerOriginalClosure');files={}
 for n,obj in sorted(observed.items()):
  for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig']:
   f=obj.with_suffix(suffix)
   if not f.is_file():continue
   key=str(pathlib.Path(*n.split('.')).with_suffix(suffix));h=sha(f)
   if key in known:req(known[key]['sha256']==h,'existing object conflict '+key)
   files[key]={'target':str(f),'sha256':h}
 combined=P/'root-consumer-imports';combined.mkdir(exist_ok=True)
 for rel,v in files.items():
  target=pathlib.Path(v['target']);dst=combined/rel;dst.parent.mkdir(parents=True,exist_ok=True)
  if not dst.is_symlink():dst.symlink_to(target)
  req(dst.resolve()==target.resolve(),'lock identity '+rel)
 lock=A/'ROOT_CONSUMER_IMPORT_LOCK.json';lock.write_text(json.dumps(files,sort_keys=True,separators=(',',':'))+'\n');lh=sha(lock)
 def verify():
  req(sha(lock)==lh,'changed lock')
  for rel,v in files.items():
   f=combined/rel;req(f.resolve()==pathlib.Path(v['target']).resolve() and sha(f)==v['sha256'],'changed import '+rel)
 req(observe(str(combined),'RootConsumerIsolatedClosure')==observed,'live closure mismatch');verify()
 print('ROOT_CONSUMER_IMPORT_PASS',len(observed),len(files),lh,flush=True)
 s=S/'RootAssembly.lean';o=L/'RootAssembly.olean'
 expected='b9b52233bcbdaa2eb8a474c068c13a1dd6e8d420'
 git=hashlib.sha1(('blob '+str(s.stat().st_size)+'\0').encode()+s.read_bytes()).hexdigest()
 req(git==expected,'root source not frozen')
 env=dict(os.environ,LEAN_PATH=f'{L}:{combined}');tools={n:sha(pathlib.Path('/opt/lean/bin')/n) for n in ['lean','leanchecker']}
 strict=R/'RootAssembly.strict.log';kernel=R/'RootAssembly.kernel.log'
 req(not o.exists(),'existing root consumer object: inspect instead of overwrite')
 run(['/opt/lean/bin/lean','-j1','-M8500','-DwarningAsError=true','-DmaxRecDepth=20000','-DmaxHeartbeats=4000000','--root='+str(S),'-o',str(o),str(s)],S,env,strict)
 run(['/opt/lean/bin/leanchecker','-v','RootAssembly'],L,env,kernel)
 ax={}
 for name in ['compactOfGroup','exactOfGroup','readableOfGroup','finiteOfGroup']:
  n='F031V31.'+name
  m=re.findall(r"^'"+re.escape(n)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*$",strict.read_text(),re.M)
  req(len(m)==1,'axiom audit absent '+n)
  a={x.strip() for x in m[0].split(',') if x.strip()};req(a<={'propext','Classical.choice','Quot.sound'},'axiom audit rejected '+n);ax[n]=sorted(a)
 verify();req(tools=={n:sha(pathlib.Path('/opt/lean/bin')/n) for n in tools},'compiler changed')
 rec=dict(status='PRODUCTION_ROOT_CONSUMER_PASS_CONDITIONAL_ONLY',source_git_blob=git,source_sha256=sha(s),object_sha256=sha(o),strict_exit=0,kernel_exit=0,strict_log_sha256=sha(strict),kernel_log_sha256=sha(kernel),import_lock_sha256=lh,compiler_sha256=tools,axioms=ax,final_roots_accepted=0)
 (R/'RootAssembly.json').write_text(json.dumps(rec,indent=2)+'\n');print('ROOT_CONSUMER_PASS',json.dumps(rec),flush=True)
if __name__=='__main__':main()
