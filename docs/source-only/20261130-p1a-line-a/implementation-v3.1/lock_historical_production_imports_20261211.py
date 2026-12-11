"""F031 frozen historical supplier overlay. No recompilation or recurrence generation."""
import pathlib,json,hashlib,os,subprocess
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
R=pathlib.Path('/workspace/f031-atomic-blueprint-20261210/construction-v3')
def sha(f):
 h=hashlib.sha256()
 with f.open('rb') as r:
  for b in iter(lambda:r.read(2**20),b''):h.update(b)
 return h.hexdigest()
def match(files,want,label):
 xs=[f for f in files if sha(f)==want]
 if len(xs)!=1:raise RuntimeError(f'{label}: exact matches={len(xs)}')
 return xs[0]
def main():
 census=json.loads((P/'audit/HISTORICAL99_SUPPLIER_RECEIPT_CENSUS_20261211.json').read_text())
 rows=[census['first']]+census['modules']
 assert len(rows)==56 and sum(r['count'] for r in rows)==3456
 prev=41984
 matches={}
 overlay=P/'historical-imports';overlay.mkdir(exist_ok=True)
 for r in rows:
  n=r['module'];assert r['first']==prev+1 and r['last']-r['first']+1==r['count'];prev=r['last']
  src=match(R.rglob(n+'.lean'),r['source_sha256'],n+' source')
  obj=match(R.rglob(n+'.olean'),r['object_sha256'],n+' object')
  for suf in ['.olean','.olean.private','.olean.server','.ir','.ir.sig']:
   f=obj.with_suffix(suf)
   if not f.is_file():continue
   dest=overlay/(n+suf)
   if not dest.exists():dest.symlink_to(f)
   assert dest.resolve()==f.resolve()
   matches[dest.name]={'target':str(f),'sha256':sha(f)}
  assert sha(src)==r['source_sha256']
 assert prev==45440
 data=json.dumps(matches,sort_keys=True,separators=(',',':'))+'\n'
 (P/'audit/HISTORICAL_IMPORT_OVERLAY.json').write_text(data)
 print('HISTORICAL_EXACT_OBJECT_MATCH',len(rows),len(matches),hashlib.sha256(data.encode()).hexdigest(),flush=True)
 # Validate live import closure against the already locked page closure.
 # No ambient LEAN_PATH; no historical modules can override canonical objects.
 audit=P/'audit/HistoricalLiveImport.lean'
 audit.write_text('import CanonicalRootContract\nimport Block0071\nimport TableBatch0098b\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  for m in env.header.moduleNames do\n    let p ← Lean.findOLean m\n    IO.println s!"F031_IMPORT\\t{m}\\t{p}"\n')
 env=dict(os.environ,LEAN_PATH=f'{P}/lib:{P}/locked-imports:{overlay}')
 log=P/'audit/HISTORICAL_LIVE_IMPORT.log'
 with log.open('w') as f:
  subprocess.run(['/opt/lean/bin/lean','-j1','-M8500','-DwarningAsError=true',str(audit)],cwd=audit.parent,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
 chosen={l.split('\t')[1]:pathlib.Path(l.split('\t')[2]).resolve() for l in log.read_text().splitlines() if l.startswith('F031_IMPORT\t')}
 base=json.loads((P/'audit/IMPORT_SELECTION.json').read_text())
 for n,f in base.items():assert chosen[n]==pathlib.Path(f).resolve(),n
 for r in rows:
  n=r['module'];assert n in chosen and sha(chosen[n])==r['object_sha256'],n
 extra=set(chosen)-set(base)
 assert extra=={r['module'] for r in rows},sorted(extra)
 print('HISTORICAL_LIVE_IMPORT_PASS',len(chosen),len(extra),flush=True)
if __name__=='__main__':main()
