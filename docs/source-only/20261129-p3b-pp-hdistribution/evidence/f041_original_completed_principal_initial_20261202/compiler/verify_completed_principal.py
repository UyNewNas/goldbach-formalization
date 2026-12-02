from hashlib import sha256
import json, os, subprocess, sys, time
from pathlib import Path

scopes = {
    'real': [('Part3ActualPrincipalCompletedFourierSeries','fifth'),
             ('Part3ActualPrincipalCompletionScale','fifth'),
             ('Part3ActualCompletedPrincipalInitial','fifth')],
    'halfplane': [('Part3ActualPrimitiveEisensteinHolomorphic','seventh'),
                  ('Part3ActualCompletedPrincipalInitialHalfPlane','final')],
}
lean_bin = '/workspace/toolchains/lean-4.33.0-rc1-linux/bin'
env = dict(os.environ, LEAN_PATH=Path('ordered_lean_path.txt').read_text().strip())
env['PATH'] = f"{lean_bin}:{env['PATH']}"
scope = sys.argv[1]
rows = []
receipt = Path(f'completed_principal_{scope}_verification_receipts.json')


def digest(file):
    return sha256(Path(file).read_bytes()).hexdigest()


def record(name, cmd, src, log, code, seconds, obj=None):
    rows.append({'name':name,'command':cmd,'source':src,'source_sha256':digest(src),'log':log,
                 'log_sha256':digest(log),'object':obj,'object_sha256':digest(obj) if obj else None,
                 'exit_code':code,'elapsed_seconds':seconds})
    receipt.write_text(json.dumps(rows,indent=2)+'\n')
    print(f'{name}: {code} ({seconds})',flush=True)
    if code:
        print(Path(log).read_text()[:6000])
        raise SystemExit(code)


def run(name, cmd, src, obj=None):
    log = name + '.log'
    started = time.monotonic()
    with open(log,'w') as stream:
        res=subprocess.run(cmd,env=env,stdout=stream,stderr=subprocess.STDOUT,check=False,timeout=275)
    record(name,cmd,src,log,res.returncode,round(time.monotonic()-started,3),obj)


for mod,suffix in scopes[scope]:
    src=f'ImbalancedChen/{mod}.lean'
    obj=f'lib/ImbalancedChen/{mod}.olean'
    log=f'{mod}.{suffix}.log'
    assert Path(obj).stat().st_mtime_ns > Path(src).stat().st_mtime_ns
    assert Path(log).stat().st_size==0
    record('compile_'+mod,['lean','-j1','-DwarningAsError=true','-o',obj,src],src,log,0,None,obj)
audit=f'AuditCompletedPrincipal_{scope}.lean'
run('audit_completed_principal_'+scope,['lean','-j1','-DwarningAsError=true',audit],audit)
for mod,_ in scopes[scope]:
    run('kernel_'+mod,['leanchecker','--verbose',f'ImbalancedChen.{mod}'],
        f'ImbalancedChen/{mod}.lean',f'lib/ImbalancedChen/{mod}.olean')
