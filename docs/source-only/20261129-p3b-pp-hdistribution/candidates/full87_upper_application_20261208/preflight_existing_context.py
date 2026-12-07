"""Read only eight existing objects, then check the two actual interfaces.

No cache restoration, copying, symlink creation, dependency build or kernel
replay is performed. Supply an already prepared complete ImbalancedChen
package directory and its ordered LEAN_PATH. The script itself is NOT_RUN
until accompanied by an actual compiler receipt.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

EXPECTED = {
    'FrozenRosserPolicy': ('d6605b7b1421b6f525f505283197ec0f631892905c641f002d1052398ba02480',352608),
    'FinitePrimeGeometryCore': ('0cb79ff0e04728c8f9bf78123134d01c381b2be2aeb0bc93e07c325a127f122c',509912),
    'P1Full87ActualCompilerReads': ('b3d4eaac086c3fa59e3b658a8df879f741a5379356f5a96bf39a8bbf5d929a9b',845576),
    'P1Full87ActualFiniteEighth': ('e7f65de2d3bfd04e4f781a901e0236434b971c4661ec6cf4121907f91a647936',187520),
    'P4ACommonPolicyTaggedCompiler': ('a06ca0e4e111db5aca63bb0a002b0da70f80c6f4537bf508efabd29efaf0b406',129864),
    'P3BOriginalFull87HistoricalFirst': ('c0f109bf3dbd1cc12d279886f62ec6ac67351a7c2b24bf01eb7724fb117fc3d7',43472),
    'P3BOriginalFull87TagPreservesFirst': ('af578e9d22c57f210204497cecaf82f153837305f768c51b258da262be81335d',80568),
    'P3BTaggedHighConductorUpperTerminal': ('1a6fbd8913a991e40cd5aadee0d8f2b441570a87c1627ba67be26f6b997e914e',404936),
}
EXPECTED_SOURCE_SHA256 = 'fd9f5b659eed9b2859d7aca3caac17269e6cddd79a3c0928f7949c5b9f4c8381'

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--project-lib',required=True,help='Existing complete lib directory containing ImbalancedChen/')
    ap.add_argument('--lean-path-file',required=True,help='Existing ordered Lean path; the selected package must be first')
    ap.add_argument('--lean',required=True,help='Pinned Lean 4.33.0-rc1 executable')
    ap.add_argument('--source',default=str(Path(__file__).with_name('JointFirstPrefixPreflight.lean')))
    ap.add_argument('--output',required=True,help='New local receipt path; use task-local /tmp on a full workspace')
    ap.add_argument('--timeout',type=int,default=150)
    args=ap.parse_args()
    output=Path(args.output)
    if output.exists():
        ap.error('--output must be a new receipt path; existing files are never overwritten')
    output.parent.mkdir(parents=True,exist_ok=True)
    result={'schema':'b-joint-firstprefix-readonly-preflight-v1','status':'NOT_RUN',
      'base_b_commit':'11dc833d50abdf7b967ba0cadfcc86f7a823d093',
      'a_source_commit':'f81c00e9b5d2ae48b67c81802724eae1afbd554b',
      'expected_context':'A accepted foundation plus the exact accepted B upper object; compatibility to be checked, not assumed',
      'object_checks':[],'cache_modified':False,'dependencies_compiled':0,
      'new_production_declarations':0,'new_objects_written':0,'independent_kernel_replay':False,
      'full_B_application_compiled':False,'new_formula_closures':0}
    def finish(code):
        output.write_text(json.dumps(result,indent=2)+'\n')
        print(json.dumps(result,indent=2),flush=True)
        return code
    search=Path(args.lean_path_file).read_text().strip().split(os.pathsep)
    project=Path(args.project_lib).resolve()
    # The first ImbalancedChen package directory shadows later directories.
    package_candidates=[Path(x) for x in search if (Path(x)/'ImbalancedChen').is_dir()]
    result['ordered_lean_path']=search
    result['selected_project_lib']=str(project)
    if not package_candidates or package_candidates[0].resolve()!=project:
        result['status']='STOP_SEARCH_PATH_PACKAGE_MISMATCH'
        result['reason']='Do not silently fall through or merge package contexts.'
        return finish(2)
    mismatches=[]
    for name,(expected,size) in EXPECTED.items():
        file=project/'ImbalancedChen'/(name+'.olean')
        row={'module':'ImbalancedChen.'+name,'path':str(file),'exists':file.is_file(),
             'expected_sha256':expected,'expected_bytes':size}
        if file.is_file():
            row['resolved']=str(file.resolve())
            row['bytes']=file.stat().st_size
            # A known small target that unexpectedly becomes large is not read.
            if row['bytes']!=size:
                row['matches']=False
                row['reason']='Unexpected size; no large-file hashing or rebuild attempted.'
            else:
                row['sha256']=hashlib.sha256(file.read_bytes()).hexdigest()
                row['matches']=row['sha256']==expected
        else:
            row['matches']=False
        if not row['matches']:mismatches.append(name)
        result['object_checks'].append(row)
    if mismatches:
        result['status']='STOP_EXPECTED_OBJECT_SET_NOT_PRESENT'
        result['mismatches']=mismatches
        result['reason']='Record this exact frontier; use the existing restoration workflow or assess a bounded changed-import cone before any compile.'
        return finish(2)
    result['hashed_bytes']=sum(x['bytes'] for x in result['object_checks'])
    version=subprocess.run([args.lean,'--version'],capture_output=True,text=True,timeout=10)
    result['lean_version']=version.stdout.strip()
    if version.returncode or '4.33.0-rc1' not in version.stdout or '62eed1db4d67327ec8120be05f1a1b0847d74561' not in version.stdout:
        result['status']='STOP_TOOLCHAIN_MISMATCH'
        return finish(2)
    source=Path(args.source)
    raw=source.read_bytes()
    result['source_sha256']=hashlib.sha256(raw).hexdigest()
    result['source_file']=str(source.resolve())
    if result['source_sha256']!=EXPECTED_SOURCE_SHA256:
        result['status']='STOP_PREFLIGHT_SOURCE_MISMATCH'
        return finish(2)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(search))
    with tempfile.TemporaryDirectory(prefix='b-joint-prefix-check-',dir='/tmp') as temporary:
        src=Path(temporary)/'JointFirstPrefixPreflight.lean'
        src.write_bytes(raw)
        command=[args.lean,'-j2','-R',temporary,'-DElab.async=false','-DwarningAsError=true',str(src)]
        started=time.monotonic()
        try:
            run=subprocess.run(command,cwd='/workspace',env=env,capture_output=True,text=True,timeout=args.timeout)
            code=run.returncode;log=run.stdout+run.stderr;timed_out=False
        except subprocess.TimeoutExpired as exc:
            code=124;timed_out=True
            def text(x):return x.decode(errors='replace') if isinstance(x,bytes) else (x or '')
            log=text(exc.stdout)+text(exc.stderr)
        result['joint_check']={'command':command,'exit_code':code,'timeout':timed_out,
                              'seconds':round(time.monotonic()-started,3),'log':log}
        result['status']='PASS_JOINT_IMPORT_AND_TWO_INTERFACE_EXAMPLES' if code==0 else 'JOINT_CHECK_FAILED'
    return finish(0 if code==0 else 1)

if __name__=='__main__':
    raise SystemExit(main())
