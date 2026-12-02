"""Focused S1 checks in a new overlay; accepted source/object trees are read-only."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path('/workspace/p1a-s1-upper-20261202')
BASE = Path('/workspace/p1a-f031-forest-upper-20261202')

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    for sub in ['src/ImbalancedChen', 'lib/ImbalancedChen', 'logs']:
        (ROOT/sub).mkdir(parents=True, exist_ok=True)
    # Lean resolves the package directory before the leaf module. Keep the
    # accepted package layout available without modifying any accepted object.
    for source_object in (BASE/'lib').rglob('*'):
        if source_object.is_file():
            target = ROOT/'lib'/source_object.relative_to(BASE/'lib')
            target.parent.mkdir(parents=True, exist_ok=True)
            if not target.exists():
                target.symlink_to(source_object.resolve())
    context = json.loads((BASE/'CONTEXT.json').read_text())
    context['source_head'] = '99ce63914c95eed5e6713c0d19049bcbeb4b84bf'
    context['parent_cache_context'] = str(BASE/'CONTEXT.json')
    context['fresh_whole_branch_build'] = False
    context['LEAN_PATH'] = [str(ROOT/'lib'), *context['LEAN_PATH']]
    (ROOT/'CONTEXT.json').write_text(json.dumps(context, indent=2)+'\n')
    env = os.environ.copy()
    env['LEAN_PATH'] = ':'.join(context['LEAN_PATH'])
    results = []
    for name in sys.argv[1:]:
        source = ROOT/'src/ImbalancedChen'/(name+'.lean')
        output = ROOT/'lib/ImbalancedChen'/(name+'.olean')
        assert source.is_file() and not output.is_symlink()
        result = {'module': 'ImbalancedChen.'+name, 'source_sha256': digest(source),
                  'source_head': context['source_head'], 'fresh_whole_branch_build': False}
        for phase, argv in [
                ('normal', [context['lean'], '-DwarningAsError=true', '-o', str(output),
                            'ImbalancedChen/'+name+'.lean']),
                ('kernel', [context['checker'], '--verbose', 'ImbalancedChen.'+name])]:
            log = ROOT/'logs'/(name+'.'+phase+'.log')
            start = time.monotonic()
            with log.open('wb') as stream:
                try:
                    proc = subprocess.run(argv, cwd=ROOT/'src', env=env, stdout=stream,
                                          stderr=subprocess.STDOUT, timeout=240)
                    code = proc.returncode
                except subprocess.TimeoutExpired:
                    code = 124
            result[phase] = {'command': argv, 'exit_code': code,
                             'seconds': time.monotonic()-start, 'log': str(log),
                             'log_sha256': digest(log)}
            if code:
                print(json.dumps({'module': name, 'phase': phase, 'exit_code': code,
                                  'diagnostics': log.read_text()[-18000:]}), flush=True)
                break
        if output.exists():
            result['olean_sha256'] = digest(output)
        (ROOT/(name+'.validation.json')).write_text(json.dumps(result, indent=2)+'\n')
        print(json.dumps(result), flush=True)
        results.append(result)
        if result['normal']['exit_code'] or result.get('kernel', {}).get('exit_code', 0):
            break
    if any(r['normal']['exit_code'] or r.get('kernel', {}).get('exit_code', 0) for r in results):
        raise SystemExit(1)

if __name__ == '__main__':
    main()
