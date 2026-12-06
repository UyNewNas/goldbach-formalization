from pathlib import Path
import os,hashlib,json,gzip,subprocess,shutil,time,re,sys
d=Path.cwd();l=d/'logs/round-w16-completion';u=d/'wall-unified-20261206'
plan=json.load(open(l/'native-chain-plan.json'))
old=json.load(gzip.open('new-object-source-origins.json.gz'))
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
paths=[Path(p) for p in os.environ['LEAN_PATH'].split(':')]
def obj(m):
 r=Path(m.replace('.','/')+'.olean');return next((p/r for p in paths if (p/r).is_file()),None)
n=sys.argv[1];m='ImbalancedChen.'+n
v=plan[m];original=l/(n+'.original.lean')
assert sha(original)==v['source_sha256']
s=d/'src/ImbalancedChen'/(n+'.lean');o=u/'ImbalancedChen'/(n+'.olean')
assert not o.exists(),str(o)
shutil.copy2(original,s)
imports=re.findall(r'^import\s+([\w.]+)',s.read_text(),re.M)
assert imports==v['imports']
deps=[{'module':k,'path':str(obj(k)),'object_sha256':sha(obj(k))} for k in imports]
roots={
'P5ZU1011OriginalW16AttachedWellSupport':['native_attached_well_support','native_first_overflow_square'],
'P5ZU1011OriginalW16NativeCompletion':['actual_W16_complete_factors'],
'P5ZU1011OriginalW16FactorMonomials':['actual_W16_factorization_monomials'],
'P5ZU1011OriginalW16ResidueUniform':['actual_W16_factors_uniform_residue'],
'P5ZU1011OriginalW16SmallBetaMonomials':['actual_W16_beta_attached_monomials']}
ns='ImbalancedChen.P5Z.'+n.removeprefix('P5Z')+'.'
template=(d/'logs/round-wall-unified/knot-batch02/ImbalancedChen.P5ZU11OriginalLastPair.audit.lean').read_text()
a=l/(n+'.audit.lean')
a.write_text(template.replace('ImbalancedChen.P5ZU11OriginalLastPair',m)+'\nset_option pp.proofs false\n'+''.join('#print '+ns+k+'\n#print axioms '+ns+k+'\n' for k in roots[n]))
rows=[]
for stage,cmd in [('strict',['lean','-j1','-DwarningAsError=true','--root='+str(d/'src'),'-o',str(o),'-i',str(o.with_suffix('.ilean')),str(s)]),('audit',['lean','-j1','-DwarningAsError=true',str(a)]),('kernel',['leanchecker','--verbose',m])]:
 log=l/(n+'.'+stage+'.log');t=time.monotonic()
 with log.open('w') as f:r=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,timeout=40)
 row={'module':m,'stage':stage,'exit':r.returncode,'seconds':round(time.monotonic()-t,3),'source_sha256':sha(s),'object_sha256':sha(o) if o.is_file() else None,'original_source_sha256':v['source_sha256'],'direct_imports':deps,'command':cmd,'log':str(log.relative_to(d)),'log_sha256':sha(log)}
 rows.append(row);(l/(n+'.receipts.json')).write_text(json.dumps(rows,indent=2)+'\n')
 print(json.dumps(row),flush=True)
 if stage=='audit' or r.returncode:print(log.read_text()[-14000:],flush=True)
 if r.returncode:raise SystemExit(r.returncode)
