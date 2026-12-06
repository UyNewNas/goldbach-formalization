from pathlib import Path
import os,hashlib,json,gzip,subprocess,shutil,time,re,sys
d=Path.cwd();l=d/'logs/round-fixed-cell';a=d/'affine-cut-20261206';u=a/'lib'
old=json.load(gzip.open('new-object-source-origins.json.gz'));cut=json.load(gzip.open('w_bridge_dependency_cut.json.gz'))['remaining_builds']
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
env=dict(os.environ,LEAN_PATH=(a/'lean-path.txt').read_text().strip());paths=[Path(x) for x in env['LEAN_PATH'].split(':')]
def obj(m):
 p=Path(m.replace('.','/')+'.olean');return next((r/p for r in paths if (r/p).is_file()),None)
roots={
'P5ZU1011OriginalSixteenArithmeticEligibility':['ImbalancedChen.P5Z.U1011OriginalSixteenArithmeticEligibility.arithmeticEligible_iff'],
'P5ZU1011OriginalW16FixedCellNative':['ImbalancedChen.P5Z.U1011OriginalW16FixedCellNative.native_full_squares','ImbalancedChen.P5Z.U1011OriginalW16FixedCellNative.fixed_family_upper'],
'P5ZU1011OriginalFifteenFixedCellNative':['ImbalancedChen.P5Z.U1011OriginalFifteenFixedCellNative.fixed_family_upper'],
'P5ZU1011OriginalSixteenNearCapBoxProfiles':['ImbalancedChen.P5Z.U1011OriginalSixteenNearCapBoxProfiles.rational_parameters','ImbalancedChen.P5Z.U1011OriginalSixteenNearCapBoxProfiles.whole_box_nearcap_margins'],
'P5ZU1011OriginalSixteenStaticCellWinner':['ImbalancedChen.P5Z.U1011OriginalSixteenStaticCellWinner.chosen_ordinary_certificate'],
'P5ZU1011BufferedOrdinaryClamp':[]}
template=(d/'logs/round-wall-unified/knot-batch02/ImbalancedChen.P5ZU11OriginalLastPair.audit.lean').read_text()
for n in sys.argv[1:]:
 m='ImbalancedChen.'+n;s=a/'src/ImbalancedChen'/(n+'.lean');o=u/'ImbalancedChen'/(n+'.olean')
 expected=cut.get(m,{}).get('source_sha256') or old.get(m,{}).get('source_sha256')
 assert expected,m
 if not s.is_file():
  p=Path('/workspace/goldbach-line-a/ImbalancedChen')/(n+'.lean');assert sha(p)==expected
  shutil.copy2(p,s)
 assert sha(s)==expected and not o.exists(),m
 deps=re.findall(r'^import\s+([\w.]+)',s.read_text(),re.M)
 assert all(obj(k) is not None for k in deps),[k for k in deps if obj(k) is None]
 imports=[{'module':k,'path':str(obj(k)),'object_sha256':sha(obj(k))} for k in deps]
 au=l/(n+'.candidate.audit.lean')
 au.write_text(template.replace('ImbalancedChen.P5ZU11OriginalLastPair',m)+'\nset_option pp.proofs false\n'+''.join('#print '+k+'\n#print axioms '+k+'\n' for k in roots[n]))
 # Exact historical consumer source, default warning policy. Audit and replay independently.
 rows=[]
 for stage,cmd in [('compile',['lean','-j1','--root='+str(a/'src'),'-o',str(o),'-i',str(o.with_suffix('.ilean')),str(s)]),('audit',['lean','-j1','-DwarningAsError=true',str(au)]),('kernel',['leanchecker','--verbose',m])]:
  log=l/(n+'.candidate.'+stage+'.log');t=time.monotonic()
  with log.open('w') as f:r=subprocess.run(cmd,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=50)
  row={'module':m,'stage':stage,'exit':r.returncode,'seconds':round(time.monotonic()-t,3),'source_sha256':sha(s),'object_sha256':sha(o) if o.is_file() else None,'direct_imports':imports,'command':cmd,'log':str(log.relative_to(d)),'log_sha256':sha(log)}
  rows.append(row);(l/(n+'.candidate.receipts.json')).write_text(json.dumps(rows,indent=2)+'\n')
  print(json.dumps({k:row[k] for k in ['module','stage','exit','seconds','object_sha256']}),flush=True)
  if r.returncode or stage=='audit':print(log.read_text()[-10000:],flush=True)
  if r.returncode:raise SystemExit(r.returncode)
