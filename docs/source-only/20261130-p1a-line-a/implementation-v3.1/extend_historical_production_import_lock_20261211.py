"""Extend the frozen F031 import lock for historical suppliers; never rebuild."""
import pathlib,os,json,hashlib,subprocess
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
R=pathlib.Path('/workspace/f031-atomic-blueprint-20261210/construction-v3/table-045377-045440')
V=pathlib.Path('/workspace/f031-v31-canonical-validation.7dIsFT/lib')
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(2**20),b''):h.update(b)
 return h.hexdigest()
def closure(path,imports,label):
 f=P/'audit'/f'{label}.lean';log=f.with_suffix('.log')
 f.write_text(''.join('import '+x+'\n' for x in imports)+'open Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  for m in env.header.moduleNames do\n    let p ← Lean.findOLean m\n    IO.println s!"F031_IMPORT\\t{m}\\t{p}"\n')
 with log.open('w') as out:
  r=subprocess.run(['/opt/lean/bin/lean','-j1','-M8500','-DwarningAsError=true',f.name],cwd=f.parent,env=dict(os.environ,LEAN_PATH=path),stdout=out,stderr=subprocess.STDOUT)
 if r.returncode:raise RuntimeError(log.read_text()[-4000:])
 return {l.split('\t')[1]:pathlib.Path(l.split('\t')[2]).resolve() for l in log.read_text().splitlines() if l.startswith('F031_IMPORT\t')}
def main():
 base={n:pathlib.Path(f).resolve() for n,f in json.loads((P/'audit/IMPORT_SELECTION.json').read_text()).items()}
 historical=json.loads((P/'audit/HISTORICAL_IMPORT_OVERLAY.json').read_text())
 orig=R.joinpath('lean-path.txt').read_text().strip()
 # First observe the historical supplier's original actual import closure.
 old=closure(orig,['TableBatch0098b'],'HistoricalOriginalClosure')
 for n,f in old.items():
  if n in base and sha(f)!=sha(base[n]):raise RuntimeError('historical/base object conflict '+n)
 for rel,v in historical.items():
  if rel.endswith('.olean') and sha(old[rel[:-6]])!=v['sha256']:raise RuntimeError('historical object mismatch '+rel)
 # HistoricalTransport is a separately validated design bridge.
 bridge=V/'HistoricalTransport.olean'
 if not bridge.is_file():raise RuntimeError('missing HistoricalTransport')
 # Resolve all required additional dependencies from exact old closure.
 overlay=P/'historical-extension';overlay.mkdir(exist_ok=True)
 extra={n:f for n,f in old.items() if n not in base}
 extra['HistoricalTransport']=bridge
 files={}
 for n,obj in sorted(extra.items()):
  rel=pathlib.Path(*n.split('.'))
  for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig']:
   f=obj.with_suffix(suffix)
   if not f.is_file():continue
   dst=overlay/rel.with_suffix(suffix);dst.parent.mkdir(parents=True,exist_ok=True)
   if not dst.is_symlink():dst.symlink_to(f)
   if dst.resolve()!=f.resolve():raise RuntimeError('overlay mismatch '+str(dst))
   files[str(dst.relative_to(overlay))]={'target':str(f),'sha256':sha(f)}
 lock=P/'audit/HISTORICAL_EXTENSION_LOCK.json';lock.write_text(json.dumps(files,sort_keys=True,separators=(',',':'))+'\n')
 # Lean selects the first root containing a package prefix. The split
 # overlay cannot supply new ImbalancedChen modules behind the base root.
 # Build a separate combined tree of file symlinks, never mutate the base.
 combined=P/'historical-combined-imports';combined.mkdir(exist_ok=True)
 base_files=json.loads((P/'audit/LOCKED_IMPORTS.json').read_text())
 for rel,v in {**base_files,**files}.items():
  if rel in base_files and rel in files and base_files[rel]['sha256']!=files[rel]['sha256']:raise RuntimeError('file conflict '+rel)
  target=pathlib.Path(v['target'])
  dst=combined/rel;dst.parent.mkdir(parents=True,exist_ok=True)
  if not dst.is_symlink():dst.symlink_to(target)
  if dst.resolve()!=target.resolve() or sha(dst)!=v['sha256']:raise RuntimeError('combined identity '+rel)
 path=f'{P}/lib:{combined}'
 live=closure(path,['CanonicalRootContract','Block0071','HistoricalTransport','TableBatch0098b'],'HistoricalExtendedClosure')
 for n,f in base.items():
  if live[n]!=f:raise RuntimeError('base path changed '+n)
 for n,f in extra.items():
  if live[n]!=f.resolve():raise RuntimeError('extra path changed '+n)
 if set(live)!=set(base)|set(extra):raise RuntimeError('unlocked modules '+str(sorted(set(live)-set(base)-set(extra))))
 for rel,v in files.items():
  f=overlay/rel
  if sha(f)!=v['sha256']:raise RuntimeError('changed extra '+rel)
 print(json.dumps(dict(status='HISTORICAL_EXTENDED_LIVE_IMPORT_PASS',base_modules=len(base),historical_original_modules=len(old),extra_modules=len(extra),extra_files=len(files),total_modules=len(live),extension_lock_sha256=sha(lock),bridge_sha256=sha(bridge)),indent=2),flush=True)
if __name__=='__main__':main()
