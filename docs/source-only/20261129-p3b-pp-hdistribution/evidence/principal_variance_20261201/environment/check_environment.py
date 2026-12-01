import hashlib,json,os,subprocess,time,shutil
from pathlib import Path
D=Path('/workspace/p3b-actual-sw-verify-20261201-94790d4')
R=D/'repo'; O=R/'.lake/build/lib/lean'; L=Path('/workspace/toolchains/lean-4.33.0-rc1-linux/bin')
E=D/('bvariance-environment-'+str(time.time_ns()));E.mkdir()
expected=json.loads("{\"sources\":[{\"module\":\"ImbalancedChen.P3BM001BDHUniformSW\",\"path\":\"ImbalancedChen/P3BM001BDHUniformSW.lean\",\"source_sha256\":\"08ca316aaf57707f7adea3518e51d16d475ed2e818a84592817108c4c43deb4f\",\"status\":\"COMPILED_DEPENDENCY_AUDITED_REPLAYED\"},{\"module\":\"ImbalancedChen.Part3SharedFirstFactorHighConductor\",\"path\":\"ImbalancedChen/Part3SharedFirstFactorHighConductor.lean\",\"source_sha256\":\"84832e83486b1f786099ba9592bbe51aa934180f037c32f83397e386b0f68fc6\",\"status\":\"COMPILED_DEPENDENCY_AUDITED_REPLAYED\"},{\"module\":\"ImbalancedChen.P3BM001BDHActualHigh\",\"path\":\"ImbalancedChen/P3BM001BDHActualHigh.lean\",\"source_sha256\":\"e3c17f1202b97321aeb0450d38985aa4b0bf6f07564ce1add74c0ba31fd46372\",\"status\":\"COMPILED_DEPENDENCY_AUDITED_REPLAYED\"},{\"module\":\"ImbalancedChen.P3BM001BDHHighBudget\",\"path\":\"ImbalancedChen/P3BM001BDHHighBudget.lean\",\"source_sha256\":\"b5470209fa36b887054450851e448a452919ff4dcaea588a55512935864f181d\",\"status\":\"COMPILED_DEPENDENCY_AUDITED_REPLAYED\"},{\"module\":\"ImbalancedChen.P3BM001FilteredBDH\",\"path\":\"ImbalancedChen/P3BM001FilteredBDH.lean\",\"source_sha256\":\"e0412a96d88d275bc6518289a3e997c0b3399d965543bfe5ca4ce4876fb1e421\",\"status\":\"COMPILED_DEPENDENCY_AUDITED_REPLAYED\"},{\"module\":\"ImbalancedChen.P3BM001BDHActualSW\",\"path\":\"ImbalancedChen/P3BM001BDHActualSW.lean\",\"source_sha256\":\"958a8360cfdd941b5e35e09953c97016615fbdeb92b4f73c9a154253b8f0732e\",\"status\":\"SOURCE_ONLY_NOT_COMPILED\"},{\"module\":\"ImbalancedChen.P3BM001ActualFilteredBDH\",\"path\":\"ImbalancedChen/P3BM001ActualFilteredBDH.lean\",\"source_sha256\":\"e94e671b9d291781e7a60aaf5ac9457108aad5f2400378a25a5cf418438d3e3b\",\"status\":\"SOURCE_ONLY_NOT_COMPILED\"},{\"module\":\"ImbalancedChen.P3BM001VarianceDiagonal\",\"path\":\"ImbalancedChen/P3BM001VarianceDiagonal.lean\",\"source_sha256\":\"3f246021a9a053c0d1cf2e26aed73993b4828180d32c4357bb57d9c498f14c97\",\"status\":\"COMPILED_DEPENDENCY_AUDITED_REPLAYED\"},{\"module\":\"ImbalancedChen.Part3DistributionTargets\",\"path\":\"ImbalancedChen/Part3DistributionTargets.lean\",\"source_sha256\":\"2eb4b81d71a619113e94610711ea95b99ca6f6b3125a64e93d7fc89dc31b02f4\",\"status\":\"COMPILED_DEFINITIONS_ONLY\"}],\"objects\":{\"ImbalancedChen.Part3SharedFirstFactorHighConductor\":{\"source_sha256\":\"84832e83486b1f786099ba9592bbe51aa934180f037c32f83397e386b0f68fc6\",\"object_sha256\":\"fa947ef3f62cc56c9cd8d99e2d4ab27f51b9519f0c8ad55b5325e5974a8cb221\",\"accepted_receipt\":\"mainline_b/evidence/high_mean/receipt.json\"},\"ImbalancedChen.P3BM001BDHActualHigh\":{\"source_sha256\":\"e3c17f1202b97321aeb0450d38985aa4b0bf6f07564ce1add74c0ba31fd46372\",\"object_sha256\":\"294d1695429aa716df7f78c3c94edf7ed5d35a032a746fdfac91224fd81eab65\",\"accepted_receipt\":\"mainline_b/evidence/high_mean/receipt.json\"},\"ImbalancedChen.P3BM001FilteredBDH\":{\"source_sha256\":\"e0412a96d88d275bc6518289a3e997c0b3399d965543bfe5ca4ce4876fb1e421\",\"object_sha256\":\"c67820c16d0a53d5660a72490a4691728a81e3dbf8c74532c3bcc3e7b096d3bf\",\"accepted_receipt\":\"mainline_b/evidence/generic_final/receipt.json\"},\"ImbalancedChen.P3BM001GramPositive\":{\"source_sha256\":\"04ba81a73688f89ce01b7e8a5fc786f695df3752860ce128d8132f25bab1aac7\",\"object_sha256\":\"5aaac035834f353fd63a23ad5f761f8b7c34b80ebf5b36a0394e9c525b8fb141\",\"accepted_receipt\":\"mainline_b/evidence/variance/receipt.json\"},\"ImbalancedChen.P3BM001VarianceDiagonal\":{\"source_sha256\":\"3f246021a9a053c0d1cf2e26aed73993b4828180d32c4357bb57d9c498f14c97\",\"object_sha256\":\"adc958f35f3cfafce0d817caf544db2364b138493cf45368b48d4ff4c15002bc\",\"accepted_receipt\":\"mainline_b/evidence/variance/receipt.json\"}}}")
receipt={'status':'STARTED','evidence_dir':str(E),'stages':[],'source_checks':{},'object_checks':{},'checker_scope':'target module replay only; no new replay in this environment check'}
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save():(E/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
def run(name,args,timeout=60,required=True):
 start=time.monotonic();p=subprocess.run(args,cwd=R,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=timeout)
 log=E/(name+'.log');log.write_text(p.stdout);receipt['stages'].append({'stage':name,'command':args,'exit_code':p.returncode,'elapsed_seconds':time.monotonic()-start,'log':str(log),'log_sha256':sha(log)});save()
 print(json.dumps({'stage':name,'exit_code':p.returncode,'output':p.stdout}),flush=True)
 if required:assert p.returncode==0,name
 return p.stdout
env=dict(os.environ,PATH=str(L)+':'+os.environ['PATH'],LEAN_NUM_THREADS='2')
try:
 receipt['git_head']=run('git-head',['git','rev-parse','HEAD']).strip()
 receipt['lean_toolchain']=(R/'lean-toolchain').read_text().strip()
 receipt['lean_version']=run('lean-version',[str(L/'lean'),'--version']).strip()
 assert receipt['lean_toolchain']=='leanprover/lean4:v4.33.0-rc1'
 assert 'version 4.33.0-rc1' in receipt['lean_version']
 receipt['mathlib_revision']=subprocess.check_output(['git','rev-parse','HEAD'],cwd=R/'.lake/packages/mathlib',text=True).strip()
 receipt['goldbach_revision']=subprocess.check_output(['git','rev-parse','HEAD'],cwd=D/'deps/goldbach',text=True).strip()
 assert receipt['mathlib_revision']=='e4c91783ca8e6a7c693ae624ade32fd22d4e43c1'
 assert receipt['goldbach_revision']=='09b97db5764ade1246bfb77206baa1b124760958'
 for s in expected['sources']:
  path=R/s['path'];got=sha(path) if path.is_file() else None;obj=O/Path(*s['module'].split('.')).with_suffix('.olean')
  receipt['source_checks'][s['module']]={'path':str(path),'expected':s['source_sha256'],'actual':got,'matches':got==s['source_sha256'],'accepted_status':s['status'],'object_exists':obj.is_file()}
  if s['status'].startswith('COMPILED'):
   assert got==s['source_sha256'],'accepted source drift: '+s['module']
   assert obj.is_file(),'accepted object absent: '+s['module']
 for m,v in expected['objects'].items():
  src=R/Path(*m.split('.')).with_suffix('.lean');obj=O/Path(*m.split('.')).with_suffix('.olean')
  receipt['object_checks'][m]={'source_sha256':sha(src),'source_matches':sha(src)==v['source_sha256'],'object_sha256':sha(obj),'object_matches':sha(obj)==v['object_sha256'],'accepted_receipt':v['accepted_receipt']}
  assert receipt['object_checks'][m]['source_matches'] and receipt['object_checks'][m]['object_matches'],'accepted object mismatch '+m
 receipt['lean_path']=str(O)+':'+run('lake-env',[str(L/'lake'),'env','printenv','LEAN_PATH']).strip()
 env['LEAN_PATH']=receipt['lean_path']
 smoke=R/'BVarianceEnvironmentSmoke.lean'
 smoke.write_text('import ImbalancedChen.P3BM001FilteredBDH\nimport ImbalancedChen.P3BM001VarianceDiagonal\n#check ImbalancedChen.Part3.M001.uniformAuxiliarySW_filteredBDH\n#check ImbalancedChen.Part3.M001.varianceBlock_re_le_centeredEnergy\n')
 run('normal-lake-import-smoke',[str(L/'lake'),'env','lean','-j2','-M12000',smoke.name],120)
 check=R/'BVarianceSignatureProbe.lean'
 check.write_text('import ImbalancedChen.P3BM001VarianceDiagonal\n#check Finset.sum_fiberwise_of_maps_to\n#check Finset.card_le_card_of_injOn\n#check Nat.divisors_subset_of_dvd\n#check Nat.divisors_mul\n#check Nat.eq_of_mul_eq_mul_right\n')
 run('requested-signature-probe',[str(L/'lean'),'-j2','-M12000',check.name],90,False)
 receipt['disk_free_bytes']=shutil.disk_usage(D).free
 receipt['status']='ACCEPTED_ENVIRONMENT_REUSABLE';receipt['exit_code']=0;save()
 print(json.dumps({'status':receipt['status'],'receipt':str(E/'receipt.json'),'disk_free_bytes':receipt['disk_free_bytes']}),flush=True)
except BaseException as e:
 receipt['status']='FAILED';receipt['error']=str(e);receipt['exit_code']=1;save()
 print(json.dumps({'status':'FAILED','error':str(e),'receipt':str(E/'receipt.json')}),flush=True)
 raise
