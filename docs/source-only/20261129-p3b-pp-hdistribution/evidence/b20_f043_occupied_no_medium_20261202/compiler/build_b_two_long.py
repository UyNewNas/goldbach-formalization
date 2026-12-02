import json
import os
import subprocess
import sys
from pathlib import Path

root = Path.cwd()
config = json.loads((root/'b_local_dependency_slice.json').read_text())
prefixes = [Path(p) for p in config['preceding_lean_path']]
destination = root/'lib/ImbalancedChen'
destination.mkdir(exist_ok=True, parents=True)
for prefix in prefixes:
    source = prefix/'ImbalancedChen'
    for original in source.rglob('*.olean'):
        target = destination/original.relative_to(source)
        if target.exists() or target.is_symlink():
            continue
        target.parent.mkdir(exist_ok=True, parents=True)
        target.symlink_to(original.resolve())
env = dict(os.environ)
env['LEAN_PATH'] = ':'.join([str(root/'lib'), *map(str,prefixes)])
env['PATH'] = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin:' + env['PATH']
stage = sys.argv[1]
force = set(sys.argv[2:])
for name, path in config['rebuild_in_order'].items():
    source = root/Path(path)
    module = name.split('.')[-1]
    out = destination/(module+'.olean')
    if out.is_file() and not out.is_symlink() and module not in force:
        print('REUSING_THIS_BUILD',module,flush=True)
    else:
        build = destination/(module+'.fresh.olean')
        namespace_root = root/'support' if Path(path).parts[0]=='support' else root
        print('COMPILING',module,flush=True)
        cmd = ['lean','-j1','-DmaxRecDepth=100000','-DmaxHeartbeats=5000000',
               '--root='+str(namespace_root),'-o',str(build),str(source)]
        subprocess.run(cmd,env=env,check=True,timeout=140)
        build.replace(out)
    if module == stage:
        break
subprocess.run(['leanchecker','--verbose','ImbalancedChen.'+stage],env=env,check=True,timeout=70)
