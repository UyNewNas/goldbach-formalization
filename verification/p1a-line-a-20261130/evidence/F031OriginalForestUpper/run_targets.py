"""Targeted F031 validation in the existing pinned P1 overlay."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path('/workspace/p1a-f031-forest-upper-20261202')
BASE = Path('/workspace/p1a-f031-forest-certificate-20261202')

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def setup():
    context = json.loads((BASE/'CONTEXT.json').read_text())
    for sub in ['src/ImbalancedChen', 'lib/ImbalancedChen', 'logs']:
        (ROOT/sub).mkdir(parents=True, exist_ok=True)
    for p in (BASE/'lib').rglob('*'):
        if p.is_file():
            target = ROOT/'lib'/p.relative_to(BASE/'lib')
            target.parent.mkdir(parents=True, exist_ok=True)
            if not target.exists():
                target.symlink_to(p.resolve())
    context['inherited_source_head'] = context.get('source_head')
    context['source_head'] = 'de87ba29ee434c60d25ccca485e742a13ec88b53'
    context['LEAN_PATH'] = [str(ROOT/'lib'), *context['LEAN_PATH']]
    (ROOT/'CONTEXT.json').write_text(json.dumps(context, indent=2)+'\n')
    return context

def main():
    context = setup()
    names = sys.argv[1:]
    env = os.environ.copy()
    env['LEAN_PATH'] = ':'.join(context['LEAN_PATH'])
    workers = int(env.get('F031_WORKERS', '2'))
    def run(name):
        source = ROOT/'src/ImbalancedChen'/(name+'.lean')
        output = ROOT/'lib/ImbalancedChen'/(name+'.olean')
        assert source.is_file()
        assert not output.is_symlink(), 'Refuse to overwrite shared accepted object'
        result = {'module':name, 'source_sha256':digest(source)}
        for phase, command in [
            ('normal',[context['lean'],'-DwarningAsError=true','-o',str(output),'ImbalancedChen/'+name+'.lean']),
            ('kernel',[context['checker'],'--verbose','ImbalancedChen.'+name])]:
            log = ROOT/'logs'/(name+'.'+phase+'.log')
            start = time.monotonic()
            with log.open('wb') as stream:
                try:
                    p = subprocess.run(command, cwd=ROOT/'src', env=env,
                                       stdout=stream, stderr=subprocess.STDOUT, timeout=240)
                    code = p.returncode
                except subprocess.TimeoutExpired:
                    code = 124
            result[phase] = {'command':command,'exit_code':code,
                             'seconds':time.monotonic()-start,
                             'log_sha256':digest(log),'log':str(log)}
            if code:
                print(json.dumps({'module':name,'phase':phase,'exit':code,
                                  'diagnostics':log.read_text()[-12000:]}),flush=True)
                break
            if name=='Probe':
                break
        if output.exists():
            result['olean_sha256'] = digest(output)
        (ROOT/(name+'.validation.json')).write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps(result),flush=True)
        return result
    if workers == 1:
        results = []
        for name in names:
            result = run(name)
            results.append(result)
            if result['normal']['exit_code'] or result.get('kernel',{}).get('exit_code',0):
                break
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
            results = list(pool.map(run,names))
    if any(r['normal']['exit_code'] or r.get('kernel',{}).get('exit_code',0) for r in results):
        raise SystemExit(1)

if __name__=='__main__':
    main()
