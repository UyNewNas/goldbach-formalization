"""External entry point for the fixed Cell06 continuation. Bootstrap uses only stdlib."""
import time
INVOCATION_START = time.monotonic()

from contextlib import contextmanager, ExitStack
import fcntl
from decimal import Decimal
import hashlib
import json
import math
import os
from pathlib import Path
import re
import stat
import sys
import types

ROOT = Path(__file__).parent
PYTHON = dict(path='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12',bytes=30894944,
              sha256='fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7')
PREDECESSORS = [('/workspace/p26-cell06-shapearrays-b1-controller-20261128/SOURCE_LOCK.json',3737,'4a3457b38743c7cc2b067a75a3670172208487e372f1cb4c0e40c20810b48109'),
                ('/workspace/p26-cell06-family-revision4-r2-20261128/SOURCE_LOCK.json',2471,'ef736daf3aaaeadb8164ca9d5608fcad833cbcfc55c63a5d6a48375ad487f24d')]
LOCAL = {'generic_source_loader','generic_common','generic_parent','generic_engine'}
R2 = {'revision4_collect','revision4_core','revision4_transport','revision4_loader','controller','templates','evidence','checkpoint'}
B1 = R2 | {'shape_source_loader','shape_engine','shape_parent','shape_common'}
COMMON = {'--controller-sha256','--source-lock-file','--source-lock-sha256'}
COMMANDS = {
    'check-bootstrap': set(),
    'collect-parent': {'--input-contract','--input-contract-sha256','--output'},
    'seed': {'--certificate','--certificate-sha256','--family'},
    'freeze': {'--family','--family-sha256','--parent-context','--parent-sha256','--epoch','--count'},
    'run': {'--epoch-directory','--family-sha256','--batch-sha256','--parent-sha256'},
}
DIR_FLAGS = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW

def require(condition, message):
    if not condition:
        raise ValueError(message)

def canonical(value):
    path=Path(value)
    require(path.is_absolute() and str(path)==str(value) and not str(path).startswith('//') and '..' not in path.parts,
            'Absolute canonical path required')
    return path

def options(argv):
    require(argv and argv[0] in COMMANDS,'Unknown command')
    command=argv[0]
    require(len(argv)%2==1,'Expected explicit option/value pairs')
    parsed=dict(zip(argv[1::2],argv[2::2],strict=True))
    expected=COMMON|COMMANDS[command]|({'--delivery-sha256'} if command!='check-bootstrap' else set())
    require(len(parsed)==len(argv)//2 and set(parsed)==expected,'Wrong or duplicate option set')
    for key,value in parsed.items():
        if key.endswith('-sha256'):
            require(re.fullmatch('[0-9a-f]{64}',value),'Malformed external identity')
        elif key not in ('--epoch','--count'):
            canonical(value)
    if command=='freeze':
        require(re.fullmatch('[1-8]',parsed['--count']) and re.fullmatch('[A-Za-z0-9][A-Za-z0-9_-]{0,63}',parsed['--epoch']),
                'Invalid epoch name/count')
    return parsed

def decode(raw):
    def pairs(rows):
        out=dict(rows)
        require(len(out)==len(rows),'Duplicate JSON key')
        return out
    def bad(token):
        raise ValueError('Nonfinite literal '+token)
    def finite(token):
        value=float(token)
        require(math.isfinite(value),'Nonfinite number '+token)
        return value
    def integer(token):
        # Decimal construction is exact and independent of the interpreter's
        # decimal-string conversion digit cap. Return an ordinary Python int.
        return int(token) if len(token)<640 else int(Decimal(token))
    return json.loads(raw,object_pairs_hook=pairs,parse_int=integer,parse_float=finite,parse_constant=bad)

@contextmanager
def directory(path):
    """Walk from / using only held, no-follow directory descriptors."""
    path=canonical(path)
    fd=os.open('/',DIR_FLAGS)
    try:
        for part in path.parts[1:]:
            child=os.open(part,DIR_FLAGS,dir_fd=fd)
            os.close(fd)
            fd=child
        yield fd
    finally:
        os.close(fd)

def read_source(path,sha,size=None):
    path=canonical(path)
    with directory(path.parent) as parent:
        fd=os.open(path.name,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK,dir_fd=parent)
        with os.fdopen(fd,'rb') as stream:
            require(stat.S_ISREG(os.fstat(fd).st_mode),'Expected regular source')
            raw=stream.read()
    require((size is None or type(size) is int and len(raw)==size) and hashlib.sha256(raw).hexdigest()==sha,
            'External byte identity differs: '+str(path))
    return raw

def raw_pin(path,raw):
    return dict(path=str(path),bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest())

def source(item):
    require(type(item) is dict and set(item)=={'path','bytes','sha256'} and type(item['bytes']) is int,'Invalid source pin')
    return read_source(item['path'],item['sha256'],item['bytes'])

def bootstrap(opts):
    require(sys.flags.isolated and sys.flags.dont_write_bytecode and sys.executable==PYTHON['path'],'Use pinned Python with -I -B')
    own=raw_pin(__file__,read_source(__file__,opts['--controller-sha256']))
    lp=canonical(opts['--source-lock-file'])
    require(lp==ROOT/'SOURCE_LOCK.json','Wrong source lock path')
    raw=read_source(lp,opts['--source-lock-sha256'])
    lockpin=raw_pin(lp,raw)
    lock=decode(raw)
    anchors=[dict(path=p,bytes=n,sha256=h) for p,n,h in PREDECESSORS]
    require(set(lock)=={'schema','controller','python','required_flags','predecessors','inputs','modules'}
            and lock['schema']=='cell06_generic_source_lock_v1' and lock['controller']==own and lock['python']==PYTHON
            and lock['required_flags']==['-I','-B'] and lock['predecessors']==anchors,'Wrong runtime/controller/source lock')
    source(PYTHON)
    b1,r2=(decode(source(p)) for p in anchors)
    modules=lock['modules']
    require(set(b1['modules'])==B1 and set(r2['modules'])==R2 and set(modules)==B1|LOCAL
            and all(modules[n]==r2['modules'][n] for n in R2) and all(modules[n]==b1['modules'][n] for n in B1)
            and all(modules[n]['path']==str(ROOT/(n+'.py')) for n in LOCAL)
            and lock['inputs']==b1['inputs'],'Wrong delegated source closure')
    # Verify the entire closure before executing even the source loader.
    raw_loader=None
    for name,item in modules.items():
        data=source(item)
        if name=='generic_source_loader':
            raw_loader=data
    for item in lock['inputs']:
        source(item)
    module=types.ModuleType('generic_bootstrap_private')
    module.__file__=modules['generic_source_loader']['path']
    exec(compile(raw_loader,module.__file__,'exec',dont_inherit=True),module.__dict__)
    loader=module.SourceLoader(modules)
    loader.bind_predecessors(b1,r2)
    return loader,lockpin,[own,lockpin,PYTHON,*anchors,*modules.values(),*lock['inputs']]

@contextmanager
def execution_lock():
    with directory(ROOT) as root:
        flags=os.O_CREAT|os.O_NOFOLLOW|os.O_RDWR|os.O_NONBLOCK
        fd=os.open('EXECUTION.lock',flags,0o600,dir_fd=root)
        try:
            st=os.fstat(fd)
            require(stat.S_ISREG(st.st_mode) and st.st_nlink==1 and st.st_uid==os.geteuid(),'Invalid EXECUTION.lock')
            fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
            require(os.path.samestat(st,os.stat('EXECUTION.lock',dir_fd=root,follow_symlinks=False)),'Detached EXECUTION.lock')
            yield
        finally:
            os.close(fd)

def certificate_path(value):
    path=canonical(value)
    require(path.parent==ROOT/'certificates' and path.suffix=='.json','Expected explicit certificates/*.json')
    return path

def write_certificate(path,body):
    raw=(json.dumps(body,ensure_ascii=False,separators=(',',':'),allow_nan=False)+'\n').encode()
    with directory(ROOT) as root:
        try:
            os.mkdir('certificates',0o700,dir_fd=root)
            os.fsync(root)
        except FileExistsError:
            pass
        parent=os.open('certificates',DIR_FLAGS,dir_fd=root)
        try:
            fd=os.open(path.name,os.O_EXCL|os.O_CREAT|os.O_WRONLY|os.O_NOFOLLOW|os.O_NONBLOCK,0o600,dir_fd=parent)
            with os.fdopen(fd,'wb') as stream:
                stream.write(raw)
                stream.flush()
                os.fsync(fd)
            os.fsync(parent)
        finally:
            os.close(parent)
    result=raw_pin(path,raw)
    source(result)
    return result

def external(path,sha):
    raw=read_source(path,sha)
    return raw_pin(path,raw),raw

def document(pin,raw):
    body=decode(raw)
    require(type(body) is dict and '_anchor' not in body and '_invocation_deadline' not in body,'Persisted transient fields')
    return dict(body,_anchor=pin)

def anchored_family_check(engine,family,check):
    """Retain observed independently anchored failures after caller identity checks."""
    c=engine.c
    with c.SeedWriteGuard(family),ExitStack() as close:
        writer=engine._Writer(close,family)
        try:
            return check()
        except Exception as exc:
            engine._sticky(writer,exc)
            raise

def operate(command,o,c,loader,controls,members,started):
    family=ROOT/'families/main'
    certificates=ROOT/'certificates'
    if command in ('collect-parent','seed'):
        for item in members:
            source(item)
    if command=='collect-parent':
        path=certificate_path(o['--output'])
        require(not os.path.lexists(family),'Family already reserved')
        require(not os.path.lexists(path),'Certificate output already exists')
        if os.path.lexists(certificates):
            with directory(certificates):
                pass
        with c.ReadOnlyGuard():
            parent=loader.load('generic_parent')
            ip=parent.INPUT
            require(o['--input-contract']==ip['path'] and o['--input-contract-sha256']==ip['sha256'],'Wrong actual input contract identity')
            body=parent.collect_b1_parent(ip,loader)
        return dict(status='PARENT_COLLECTED',certificate=write_certificate(path,body),formal_acceptance=False,Lean_commands=0)
    if command=='seed':
        require(canonical(o['--family'])==family,'Wrong family identity')
        require(not os.path.lexists(family),'Family already reserved')
        cp,_=external(certificate_path(o['--certificate']),o['--certificate-sha256'])
        fp=c.seed_family(family,cp,loader,controls)
        return dict(status='COLD_FAMILY_CREATED',family=fp,formal_acceptance=False,Lean_commands=0)
    with c.ReadOnlyGuard():
        engine=loader.load('generic_engine')
    if command=='freeze':
        require(canonical(o['--family'])==family,'Wrong family identity')
        fp,raw=external(family/'FAMILY.json',o['--family-sha256'])
        f=document(fp,raw)
        path=canonical(o['--parent-context'])
        if str(path)==f['base_context']['path']:
            pp=c.valid_pin(f['base_context'])
            require(pp['sha256']==o['--parent-sha256'],'Wrong external parent identity')
        else:
            require(path.parent.name=='accepted-contexts' and path.parent.parent.parent==family/'batches','Foreign parent identity')
            pp,_=external(path,o['--parent-sha256'])
    else:
        stage=canonical(o['--epoch-directory'])
        require(stage==engine._stage(family,stage.name),'Wrong epoch-directory identity')
        bp,raw=external(stage/'BATCH.json',o['--batch-sha256'])
        b=document(bp,raw)
        fp=c.valid_pin(b['family'])
        require(fp['path']==str(family/'FAMILY.json') and fp['sha256']==o['--family-sha256']
                and c.valid_pin(b['parent_context'])['sha256']==o['--parent-sha256'],'Wrong external family or parent identity')
        f=anchored_family_check(engine,family,lambda: document(fp,source(fp)))
    def check_family():
        engine._family(family,f)
        c._require_same_certificate(f['code_pins'],controls)
        for item in members:
            source(item)
        with c.ReadOnlyGuard():
            loader.load('generic_parent').verify_family_authority(f)
        if command=='run':
            engine._batch_shell(stage,f,b)
    anchored_family_check(engine,family,check_family)
    if command=='freeze':
        bp=engine.freeze_epoch(family,f,pp,o['--epoch'],int(o['--count']))
        return dict(status='BATCH_FROZEN',batch=bp,formal_acceptance=False,Lean_commands=0)
    f['_invocation_deadline']=started+3600-30
    try:
        seal=engine.run_batch(stage,f,b)
    except engine.BudgetDeferred as exc:
        return dict(status='UNSTARTED_MODE_DEFERRED',batch=bp,reason=str(exc),formal_acceptance=False,
                    COMMAND_created_for_deferred_mode=False,may_resume_same_batch=True)
    context=c.pin_file(stage/'accepted-contexts'/(b['owners'][-1]+'.json'))
    return dict(status='BATCH_ACCEPTED',seal=seal,context=context,formal_acceptance=True,
                original_full_snapshot_verified=False,Cell06_integral_complete=False,P2_6_complete=False)

def production_delivery(opts):
    lock_path=canonical(opts['--source-lock-file'])
    require(lock_path==ROOT/'SOURCE_LOCK.json','Wrong source lock path')
    expected_lock,_=external(lock_path,opts['--source-lock-sha256'])
    dp,data=external(ROOT/'DELIVERY.json',opts['--delivery-sha256'])
    manifest=decode(data)
    require(type(manifest) is dict and set(manifest)=={'schema','source_lock','host','members','formal_acceptance'}
            and manifest['schema']=='cell06_generic_delivery_v1' and manifest['formal_acceptance'] is False
            and manifest['source_lock']==expected_lock and type(manifest['members']) is list,
            'Wrong source/delivery identity or schema')
    for member in (manifest['source_lock'],manifest['host'],*manifest['members']):
        require(type(member) is dict and set(member)=={'path','bytes','sha256'} and type(member['path']) is str
                and type(member['bytes']) is int and member['bytes']>=0 and type(member['sha256']) is str
                and re.fullmatch('[a-f0-9]{64}',member['sha256']),'Wrong delivery member identity')
        canonical(member['path'])
    paths=[member['path'] for member in manifest['members']]
    require(paths==sorted(set(paths)) and expected_lock in manifest['members']
            and manifest['host'] in manifest['members'] and manifest['host']['path']==str(ROOT/'HOST_REPORT.json'),
            'Wrong source/delivery identity or host binding')
    return dp,manifest


def main(argv):
    opts=options(argv)
    command=argv[0]
    if command!='check-bootstrap':
        dp,manifest=production_delivery(opts)
    loader,lp,controls=bootstrap(opts)
    common=loader.load('generic_common')
    with common.ProcessGuard(command):
        if command=='check-bootstrap':
            with common.ReadOnlyGuard():
                loader.load('generic_parent')
                loader.load('generic_engine')
            result=dict(status='SOURCE_BOOTSTRAP_ONLY',source_lock=lp,executor_calls=0,Lean_commands=0,G_runs=0,seed_runs=0,formal_acceptance=False)
        else:
            with execution_lock():
                controls=common.unique([*controls,dp,*manifest['members']])
                result=operate(command,opts,common,loader,controls,manifest['members'],INVOCATION_START)
    print(json.dumps(result,allow_nan=False))

if __name__=='__main__':
    try:
        main(sys.argv[1:])
    except (ValueError,RuntimeError,OSError,KeyError,TypeError) as exc:
        print(json.dumps(dict(status='BLOCKED',reason=str(exc),formal_acceptance=False)),file=sys.stderr)
        raise SystemExit(1)
