"""Host-only, exclusive static gates. Run with the reviewed Python -I -B."""
from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import time
import types
import unittest

ROOT=Path(__file__).parent
HIST=ROOT/'task-evidence/task4'
R1=HIST/'fix-round1'
PREVIOUS=ROOT/'task-evidence/final-fix'
EV=ROOT/'task-evidence/task5-native'
GATES=EV/'final'
PYTHON=dict(path='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12',bytes=30894944,
            sha256='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7')
PREDECESSORS=[
    dict(path='/workspace/p26-cell06-shapearrays-b1-controller-20261128/SOURCE_LOCK.json',bytes=3737,sha256='4a3457b38743c7cc2b067a75a3670172208487e372f1cb4c0e40c20810b48109'),
    dict(path='/workspace/p26-cell06-family-revision4-r2-20261128/SOURCE_LOCK.json',bytes=2471,sha256='ef736daf3aaaeadb8164ca9d5608fcad833cbcfc55c63a5d6a48375ad487f24d')]
LOCAL=('generic_common','generic_parent','generic_engine','generic_source_loader')
TEST_MODULES=('test_generic_cli.py','test_generic_host.py')
TESTS=(*TEST_MODULES,'generic_host_fixture.py')
DOCS=('README.md','CLI.md','PROGRESS.md')
CONDITION=('Before each actual job the operator verifies single-active MCP management, no surviving task descendants '
           'and exclusive cooperative workspace ownership. No concurrent workspace writes, including root journals, '
           'submission copies or responses. Stage status outside /workspace until exit. Same-UID empty-directory '
           'replacement before first open and arbitrary rename exceed the isolation provided by these APIs and locks.')

@contextmanager
def directory(path):
    if not path.is_absolute() or '..' in path.parts:
        raise ValueError('Expected absolute directory')
    flags=os.O_RDONLY|os.O_DIRECTORY|os.O_NOFOLLOW
    fd=os.open('/',flags)
    try:
        for name in path.parts[1:]:
            nxt=os.open(name,flags,dir_fd=fd)
            os.close(fd)
            fd=nxt
        yield fd
    finally:
        os.close(fd)

def raw(path):
    path=Path(path)
    with directory(path.parent) as parent:
        fd=os.open(path.name,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK,dir_fd=parent)
        with os.fdopen(fd,'rb') as stream:
            if not stat.S_ISREG(os.fstat(fd).st_mode):
                raise ValueError('Expected regular static input')
            return stream.read()

def pin(path):
    data=raw(path)
    return dict(path=str(path),bytes=len(data),sha256=hashlib.sha256(data).hexdigest())

def checked(item):
    if pin(item['path'])!=item:
        raise ValueError('Frozen member identity changed: '+item['path'])

def doc(path):
    return json.loads(raw(path))

@contextmanager
def exclusive(path):
    if not path.is_relative_to(ROOT):
        raise ValueError('Output outside host root')
    with directory(path.parent) as parent:
        fd=os.open(path.name,os.O_CREAT|os.O_EXCL|os.O_WRONLY|os.O_NONBLOCK|os.O_NOFOLLOW,0o600,dir_fd=parent)
        with os.fdopen(fd,'wb') as out:
            yield out
            out.flush()
            os.fsync(fd)
        os.fsync(parent)

def put(path,value):
    with exclusive(path) as stream:
        stream.write((json.dumps(value,indent=2,ensure_ascii=False,allow_nan=False)+'\n').encode())
    return pin(path)

def source_lock():
    for p in [PYTHON,*PREDECESSORS]:
        checked(p)
    b1,r2=(doc(p['path']) for p in PREDECESSORS)
    if len(b1['modules'])!=12 or len(r2['modules'])!=8 or any(b1['modules'][n]!=v for n,v in r2['modules'].items()):
        raise ValueError('Predecessor source closure differs')
    modules={**b1['modules'],**{n:pin(ROOT/(n+'.py')) for n in LOCAL}}
    for p in [*modules.values(),*b1['inputs']]:
        checked(p)
    return dict(schema='cell06_generic_source_lock_v1',controller=pin(ROOT/'generic_controller.py'),python=PYTHON,
                required_flags=['-I','-B'],predecessors=PREDECESSORS,inputs=b1['inputs'],modules=modules)

def freeze():
    lock=source_lock()
    sp=put(ROOT/'SELF.json',lock['controller'])
    lp=put(ROOT/'SOURCE_LOCK.json',lock)
    # The earlier test lock identifies the static task evidence and rulings.
    # Preserve those references while replacing the deployment files at ROOT.
    prior=doc(EV/'prior-inodes/TEST_SOURCE_LOCK.json')
    preserved=[p for p in prior['members'] if Path(p['path']).parent!=ROOT]
    members=[sp,lp,*preserved]
    members.extend(pin(ROOT/n) for n in (*TESTS,*DOCS,'FREEZE_DELIVERY.py'))
    members.extend(pin(PREVIOUS/n) for n in ('combined.log','combined.log.receipt.json','bootstrap.log','bootstrap.log.receipt.json'))
    members.extend(pin(EV/n) for n in ('archive-static.py','prepare-locks.py','before-pins.json','actual-before.json','actual-plan.py',
                                       'source-snapshots.json','source.diff','check.py','test-ids.json','verify-static.py'))
    for group in doc(EV/'source-snapshots.json').values():
        members.extend(group)
    members.append(pin(EV/'trace-fullwidth.py'))
    members.extend(pin(GATES/n) for n in ('before-pins.json','prepare.py','check.py','source.diff','source-snapshots.json','verify-static.py'))
    for group in doc(GATES/'source-snapshots.json').values():
        members.extend(group)
    for phase in (EV,GATES):
        for receipt in sorted(phase.glob('*.receipt.json')):
            members.extend([pin(receipt),doc(receipt)['log']])
    for item in members:
        checked(item)
    by_path={p['path']:p for p in members}
    put(ROOT/'TEST_SOURCE_LOCK.json',dict(schema='cell06_generic_host_test_sources_v1',source_lock=lp,
        members=[by_path[k] for k in sorted(by_path)],runtime=PYTHON,expected_ids=doc(EV/'test-ids.json')))


def run_check(argv,name):
    start=time.monotonic()
    log=GATES/name
    with exclusive(log) as out:
        result=subprocess.run(argv,cwd=ROOT,stdout=out,stderr=subprocess.STDOUT,check=False)
    receipt=dict(argv=argv,cwd=str(ROOT),returncode=result.returncode,seconds=time.monotonic()-start,log=pin(log))
    put(GATES/(name+'.receipt.json'),receipt)
    if result.returncode:
        raise RuntimeError('Gate failed, raw output retained: '+str(log))
    return receipt

def locked_test_sources(test):
    expected={ROOT/name for name in TEST_MODULES}
    if set(ROOT.glob('test_generic_*.py'))!=expected:
        raise ValueError('Unexpected host test-module namespace')
    entries=[p for p in test['members'] if Path(p['path']) in expected]
    if len(entries)!=len(expected) or {Path(p['path']) for p in entries}!=expected:
        raise ValueError('Both host test modules must be independently locked')
    sources={}
    for p in entries:
        path=Path(p['path'])
        data=raw(path)
        if type(p['bytes']) is not int or len(data)!=p['bytes'] or hashlib.sha256(data).hexdigest()!=p['sha256']:
            raise ValueError('Host test module changed')
        sources[path]=data
    return sources


def run_locked_suite(lock_sha):
    lock_path=ROOT/'TEST_SOURCE_LOCK.json'
    data=raw(lock_path)
    if hashlib.sha256(data).hexdigest()!=lock_sha:
        raise ValueError('Host test lock changed')
    lock=json.loads(data)
    sources=locked_test_sources(lock)
    suite=unittest.TestSuite()
    for path,source in sorted(sources.items()):
        module=types.ModuleType(path.stem)
        module.__file__=str(path)
        sys.modules[module.__name__]=module
        exec(compile(source,str(path),'exec'),module.__dict__)
        suite.addTests(unittest.defaultTestLoader.loadTestsFromModule(module))
    def ids(group):
        for item in group:
            if isinstance(item,unittest.TestSuite):
                yield from ids(item)
            else:
                yield item.id()
    if sorted(ids(suite))!=lock['expected_ids']:
        raise ValueError('Host test roster differs')
    if not unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful():
        raise SystemExit(1)


def host():
    test=doc(ROOT/'TEST_SOURCE_LOCK.json')
    lock=source_lock()
    if doc(ROOT/'SOURCE_LOCK.json')!=lock:
        raise ValueError('Source inputs drifted after freeze')
    for p in test['members']:
        checked(p)
    python=[PYTHON['path'],'-I','-B']
    locked_test_sources(test)
    combined=run_check([*python,str(ROOT/'FREEZE_DELIVERY.py'),'locked-suite',pin(ROOT/'TEST_SOURCE_LOCK.json')['sha256']],'combined.log')
    output=raw(combined['log']['path']).decode()
    count=int(re.search(r'^Ran (\d+) tests in ',output,re.M).group(1))
    ids=sorted(re.findall(r'^test\w* \((test_generic_[^()]+)\) \.\.\.',output,re.M))
    if count!=len(ids) or ids!=test['expected_ids'] or not re.search(r'^OK$',output,re.M):
        raise RuntimeError('Unexpected combined suite count/status')
    lp=test['source_lock']
    boot=run_check([*python,str(ROOT/'generic_controller.py'),'check-bootstrap','--controller-sha256',lock['controller']['sha256'],
                    '--source-lock-file',lp['path'],'--source-lock-sha256',lp['sha256']],'bootstrap.log')
    result=doc(boot['log']['path'])
    if result!=dict(status='SOURCE_BOOTSTRAP_ONLY',source_lock=lp,executor_calls=0,Lean_commands=0,G_runs=0,seed_runs=0,formal_acceptance=False):
        raise RuntimeError('Unexpected source-only status')
    if doc(ROOT/'SOURCE_LOCK.json')!=source_lock():
        raise ValueError('Source changed during verification')
    for p in test['members']:
        checked(p)
    hp=put(ROOT/'HOST_REPORT.json',dict(schema='cell06_generic_source_host_report_v1',status='HOST_SYNTHETIC_AND_SOURCE_BOOTSTRAP_PASS',
        combined=combined,tests=count,source_only=boot,bootstrap_result=result,source_lock=lp,test_source_lock=pin(ROOT/'TEST_SOURCE_LOCK.json'),
        pinned_module_names=sorted(lock['modules']),template_inputs=lock['inputs'],predecessors=PREDECESSORS,python=PYTHON,
        runtime_alias_policy=dict(count=12,scope='full G reader only',source=lock['modules']['generic_common']),
        source_findings={'M1':'finite JSON and arbitrary precision integers','M2':'descriptor-bound source and predecessor reads',
                         'T2-M3':'bounded post-lock parent-sync failure','T3-M1':'typed finite optional deadline at common family entry'},
        operator_condition=CONDITION,real_operator_condition_verified=False,production_collector_runs=0,production_seed_runs=0,
        production_G_runs=0,production_Lean_commands=0,production_counts_scope='this host gate',round='actual-input external native transport',blocking_findings_repaired=['T4-C1','T4-I1','FINAL-I1','FINAL-I2'],
        closed_prior_minors=['M1','M2','T2-M3','T3-M1'],closed_final_minors=['T4-M1','T4-M2','T4-R1-M1'],
        evidence_projection=pin(R1/'evidence-reference.json'),prior_review='Five final findings independently closed',
        review='Task 5 external native transport scoped review pending',
        formal_acceptance=False,original_full_snapshot_verified=False,Cell06_integral_complete=False,P2_6_complete=False))
    members={p['path']:p for p in [*test['members'],hp,pin(ROOT/'TEST_SOURCE_LOCK.json'),lock['controller'],*lock['modules'].values(),
                                *PREDECESSORS,*lock['inputs'],PYTHON,combined['log'],boot['log'],
                                pin(GATES/'combined.log.receipt.json'),pin(GATES/'bootstrap.log.receipt.json')]}
    for p in members.values():
        checked(p)
    delivery=put(ROOT/'DELIVERY.json',dict(schema='cell06_generic_delivery_v1',source_lock=lp,host=hp,
        members=[members[k] for k in sorted(members)],formal_acceptance=False))
    print(json.dumps(dict(delivery=delivery,host=hp,source_lock=lp,bootstrap=boot['log'],tests=count)))

if __name__=='__main__':
    if sys.executable!=PYTHON['path'] or not sys.flags.isolated or not sys.flags.dont_write_bytecode:
        raise SystemExit('Use reviewed Python -I -B')
    if sys.argv[1:]==['locks']:
        freeze()
    elif len(sys.argv)==3 and sys.argv[1]=='locked-suite' and re.fullmatch('[a-f0-9]{64}',sys.argv[2]):
        run_locked_suite(sys.argv[2])
    elif sys.argv[1:]==['host']:
        host()
    else:
        raise SystemExit('Explicit host-only phase: locks or host')
