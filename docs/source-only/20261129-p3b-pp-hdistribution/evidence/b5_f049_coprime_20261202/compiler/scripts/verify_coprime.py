from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import time

stage = Path(__file__).resolve().parents[1]
manifest = json.loads((stage/'input_manifest.json').read_text())
env = os.environ.copy()
env['LEAN_PATH'] = (stage/'ordered_lean_path.txt').read_text().strip()
lean = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin/lean'
checker = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin/leanchecker'
old_names = ['PowerErrorBudget','TotientReciprocalBudget']
new_names = ['P3BActualCoprimeMeanCorrection','P3BActualCoprimeMeanCorrectionTerminal']
receipts = []

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def run(label,cmd,source,obj):
    log=stage/'logs'/(label+'.log')
    start=time.monotonic()
    print('START '+label,flush=True)
    with log.open('wb') as out:
        try:
            result=subprocess.run(cmd,cwd=stage,env=env,stdout=out,
                                  stderr=subprocess.STDOUT,timeout=240)
            code=result.returncode
        except subprocess.TimeoutExpired:
            code=124
    receipt={'label':label,'command':cmd,'cwd':str(stage),'exit_code':code,
             'elapsed_seconds':time.monotonic()-start,'source':str(source),
             'source_sha256':sha(source),'object':str(obj),
             'object_sha256':sha(obj) if obj.is_file() else None,
             'log':str(log),'log_bytes':log.stat().st_size,'log_sha256':sha(log),
             'fresh_replay_all_imports':False}
    receipts.append(receipt)
    log.with_suffix('.receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    (stage/'coprime_verification_receipts.json').write_text(json.dumps(receipts,indent=2)+'\n')
    txt=log.read_text(errors='replace')
    if code or re.search(r'declaration uses [\x27`]sorry[\x27`]',txt):
        print(txt[-24000:],flush=True)
        raise SystemExit(code or 1)
    print('PASS '+label+' seconds='+str(round(receipt['elapsed_seconds'],3)),flush=True)
    return txt

for name in old_names:
    data=manifest['coprime_existing_suppliers']['ImbalancedChen.'+name]
    source=Path(data['staged'])
    assert sha(source)==data['sha256']
    dst=stage/'ImbalancedChen'/(name+'.lean')
    shutil.copyfile(source,dst)

for name in old_names+new_names:
    source=stage/'ImbalancedChen'/(name+'.lean')
    obj=stage/'lib/ImbalancedChen'/(name+'.olean')
    for suffix in ['', '.private','.server']:
        p=Path(str(obj)+suffix)
        if p.is_symlink():p.unlink()
    run('compile_'+name,[lean,'-o',str(obj),str(source)],source,obj)

source=stage/'AuditF044.lean'
obj=stage/'lib/AuditF044.olean'
txt=run('AuditF044',[lean,'-o',str(obj),str(source)],source,obj)
entries=re.findall(r'depends on axioms:\s*\[([^]]*)\]',txt,re.S)
assert len(entries)==4,len(entries)
for entry in entries:
    assert set(x.strip() for x in entry.split(',')) <= {'propext','Classical.choice','Quot.sound'},entry
assert 'F044_DECLARATION_GRAPH_WRITTEN' in txt
print(txt,flush=True)

for name in old_names+new_names:
    module='ImbalancedChen.'+name
    source=stage/'ImbalancedChen'/(name+'.lean')
    obj=stage/'lib/ImbalancedChen'/(name+'.olean')
    txt=run('kernel_'+name,[checker,'--verbose',module],source,obj)
    assert 'replaying '+module in txt
print('F044_ACTUAL_COMPACT_CORRECTION_VERIFIED',flush=True)
