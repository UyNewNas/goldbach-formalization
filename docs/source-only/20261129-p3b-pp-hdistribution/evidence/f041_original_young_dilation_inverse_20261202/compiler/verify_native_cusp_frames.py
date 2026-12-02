from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import time

stages = {
    'Frame': ('Part3NativeAllCuspFrameCovariance', 'second'),
    'Rows': ('Part3ActualNativeCuspRowClasses', 'fourth'),
    'Parameters': ('Part3ActualCuspDenominatorClasses', 'final'),
    'Inversion': ('Part3ActualYoungInitialFourierInversion', 'third'),
    'Dilation': ('Part3ActualYoungDilationInverse', 'third'),
}
lean_bin = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin'
env = dict(os.environ, LEAN_PATH=Path('ordered_lean_path.txt').read_text().strip())
env['PATH'] = f"{lean_bin}:{env['PATH']}"


def sha(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def run(name, cmd, src, obj=None):
    log = f'{name}.log'
    start = time.monotonic()
    with open(log, 'w') as stream:
        result = subprocess.run(cmd, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                check=False, timeout=240)
    return record(name, cmd, src, log, result.returncode, round(time.monotonic()-start, 3), obj)


def record(name, cmd, src, log, code, seconds, obj=None):
    row = {'name':name,'command':cmd,'source':src,'source_sha256':sha(src),'log':log,
           'log_sha256':sha(log),'object':obj,'object_sha256':sha(obj) if obj else None,
           'exit_code':code,'elapsed_seconds':seconds}
    print(f'{name}: {code} ({seconds})', flush=True)
    if code:
        print(Path(log).read_text()[:6000])
        raise SystemExit(code)
    return row


for stage in sys.argv[1:]:
    mod, compile_suffix = stages[stage]
    src = f'ImbalancedChen/{mod}.lean'
    obj = f'lib/ImbalancedChen/{mod}.olean'
    log = f'{mod}.{compile_suffix}.log'
    assert Path(obj).stat().st_mtime_ns > Path(src).stat().st_mtime_ns
    assert Path(log).stat().st_size == 0
    rows = [record('compile_'+mod,['lean','-j1','-DwarningAsError=true','-o',obj,src],src,log,0,None,obj)]
    audit = f'AuditNativeCusp{stage}.lean'
    rows.append(run('audit_native_cusp_'+stage.lower(),['lean','-j1','-DwarningAsError=true',audit],audit))
    rows.append(run('kernel_'+mod,['leanchecker','--verbose',f'ImbalancedChen.{mod}'],src,obj))
    Path(f'native_cusp_{stage.lower()}_verification_receipts.json').write_text(json.dumps(rows,indent=2)+'\n')
