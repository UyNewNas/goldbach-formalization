import hashlib
import json
import os
import subprocess
from pathlib import Path

def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()

root=Path.cwd()
prefixes=[Path(p) for p in Path('/workspace/line-b-f041-full-moduli-20261202-3yLdRB/ordered_lean_path.txt').read_text().strip().split(':')]
destination=root/'lib/ImbalancedChen'
destination.mkdir(exist_ok=True,parents=True)
for prefix in prefixes:
    src=prefix/'ImbalancedChen'
    for original in src.rglob('*.olean'):
        target=destination/original.relative_to(src)
        if target.exists() or target.is_symlink(): continue
        target.parent.mkdir(exist_ok=True,parents=True)
        target.symlink_to(original.resolve())
env=dict(os.environ)
env['LEAN_PATH']=':'.join([str(root/'lib'),*map(str,prefixes)])
env['PATH']='/workspace/toolchains/lean-4.33.0-rc1-linux/bin:'+env['PATH']
Path('ordered_lean_path.txt').write_text(env['LEAN_PATH']+'\n')
subprocess.run(['lean','--version'],env=env,check=True)
providers=['Part3HeathBrownThree','Part3LabelledHeathBrown','P5LiteralHeathBrownOccurrenceWords','P3BActualSmoothProjectedCharts','P3BActualSmoothProjectedOrderWords']
objects={}
for module in providers:
    p=destination/(module+'.olean')
    src=root/'ImbalancedChen'/(module+'.lean')
    old=p.resolve()
    old_record={'path':str(old),'sha256':sha(old)} if old.is_file() else None
    print('COMPILING',module,'canonical_input_sha256',sha(src),
          'old_loaded_object',old_record,flush=True)
    target=destination/(module+'.fresh.olean')
    cmd=['lean','-j1','-DmaxRecDepth=100000','-DmaxHeartbeats=5000000',
         '--root='+str(root),'-o',str(target),str(src)]
    subprocess.run(cmd,env=env,check=True,timeout=100)
    target.replace(p)
    subprocess.run(['leanchecker','--verbose','ImbalancedChen.'+module],env=env,check=True,timeout=65)
    objects[module]={'old':old_record,'fresh':{'path':str(p),'sha256':sha(p)},'source_sha256':sha(src)}
    print('SOURCE_KERNEL_PASS',module,objects[module]['fresh']['sha256'],flush=True)
Path('provider_objects.json').write_text(json.dumps(objects,indent=2)+'\n')
