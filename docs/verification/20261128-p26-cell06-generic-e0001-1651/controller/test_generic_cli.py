"""Disposable host installations. Production collector/seed/G/Lean are never invoked."""
import copy
import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import py_compile
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import generic_common as common
import generic_controller as cli
import generic_parent as parent
from generic_host_fixture import epoch_fixture, isolated_seed_store, seed_fixture

SCRATCH = ROOT/'task-evidence/task4'
MODULES = ('generic_source_loader', 'generic_common', 'generic_parent', 'generic_engine')

def write(path, value):
    path.write_text(json.dumps(value, indent=2)+'\n')
    return common.pin_file(path)

class TemporaryCase(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(dir=SCRATCH)
        self.addCleanup(directory.cleanup)
        self.tmp = Path(directory.name)

class MinorTests(TemporaryCase):
    def test_independent_public_process_audit_exact_altered_and_replay(self):
        exact=('host-probe',['host-probe','first'],str(self.tmp),{'TEST':'1'})
        altered=(exact[0],[exact[0],'altered'],*exact[2:])
        for command in ('check-bootstrap','collect-parent','seed','freeze','run'):
            with self.subTest(command=command),common.ProcessGuard(command):
                token=common._epoch_spawn.set(exact)
                try:
                    with self.assertRaises(common.IntegrityError):
                        sys.audit('subprocess.Popen',*altered)
                    if command=='run':
                        sys.audit('subprocess.Popen',*exact)
                    else:
                        with self.assertRaises(common.IntegrityError):
                            sys.audit('subprocess.Popen',*exact)
                    with self.assertRaises(common.IntegrityError):
                        sys.audit('subprocess.Popen',*exact)
                finally:
                    common._epoch_spawn.reset(token)

    def test_host_refuses_unlocked_test_module_before_subprocess(self):
        import FREEZE_DELIVERY as gates
        expected=[self.tmp/n for n in ('test_generic_cli.py','test_generic_host.py')]
        for path in expected:
            path.write_text('')
        sentinel=self.tmp/'imported'
        foreign=self.tmp/'test_generic_unlisted.py'
        foreign.write_text(f"from pathlib import Path\nPath({str(sentinel)!r}).touch()\n")
        write(self.tmp/'SOURCE_LOCK.json',{})
        lock=self.tmp/'TEST_SOURCE_LOCK.json'
        pins=[common.pin_file(p) for p in expected]
        with patch.object(gates,'ROOT',self.tmp),patch.object(gates,'EV',self.tmp), \
                patch.object(gates,'source_lock',return_value={}), \
                patch.object(gates,'run_check',side_effect=AssertionError('host subprocess gate reached')) as gate, \
                patch.object(subprocess,'run',side_effect=AssertionError('unexpected subprocess')) as spawn:
            for kind in ('extra','unlocked','substituted'):
                with self.subTest(kind=kind):
                    gate.reset_mock()
                    spawn.reset_mock()
                    if kind=='unlocked':
                        foreign.unlink()
                    members=pins[:1] if kind=='unlocked' else pins
                    if kind=='substituted':
                        expected[1].write_text('changed')
                    write(lock,{'members':members,'expected_ids':[]})
                    with self.assertRaises(ValueError):
                        gates.host()
                    self.assertFalse(sentinel.exists())
                    spawn.assert_not_called()
                    gate.assert_not_called()

    def test_m1_overflow_and_finite_numbers(self):
        for decode in (cli.decode, common.strict_json):
            for token in ('1e999','-1e999','Infinity','NaN'):
                with self.subTest(decode=decode.__module__,token=token), self.assertRaises(ValueError):
                    decode('{"nested":['+token+']}')
            self.assertEqual(decode(str(10**200+3)),10**200+3)
            self.assertEqual(decode('1'+'0'*5000),10**5000)
            self.assertEqual(decode('1.25e-2'),0.0125)

    def test_m2_bootstrap_and_loader_same_byte_symlink_substitution(self):
        # Mirror a change after pathname inspection. The old Path.read_bytes
        # branch follows the alias; a no-follow openat rejects the replacement.
        import generic_source_loader as sl
        sentinel=self.tmp/'sentinel'
        sentinel.write_text('observed_substitution = True')
        original_open=os.open
        original_read=Path.read_bytes
        for component in ('bootstrap','loader'):
            target=self.tmp/'generic_common.py'
            target.write_bytes(sentinel.read_bytes())
            item=common.pin_file(target)
            swapped=[]
            def substitute():
                if not swapped:
                    target.unlink()
                    target.symlink_to(sentinel)
                    swapped.append(True)
            def path_read(path):
                if path == target: substitute()
                return original_read(path)
            def at_open(name, flags, *args, **kwargs):
                if name==target.name and kwargs.get('dir_fd') is not None: substitute()
                return original_open(name,flags,*args,**kwargs)
            reader=common.Reader()
            pins={**reader.read(parent.B1_LOCK)['modules'],'generic_common':item}
            with patch.object(sl,'__file__',str(self.tmp/'generic_source_loader.py')):
                loader=sl.SourceLoader(pins)
            with patch.object(Path,'read_bytes',path_read),patch.object(os,'open',at_open):
                with self.subTest(reader=component),self.assertRaises((OSError,ValueError)):
                    if component=='bootstrap': cli.read_source(str(target),item['sha256'])
                    else: loader.load('generic_common')
            self.assertTrue(swapped)
            self.assertEqual(loader.executed,[])
            target.unlink()

    def test_m2_directory_replacement_and_predecessor_lock_fd_reads(self):
        import generic_source_loader as sl
        target_dir=self.tmp/'source-dir'
        outside=self.tmp/'outside'
        outside.mkdir()
        (outside/'generic_common.py').write_text('ambient = True')
        original_open=os.open
        original_read=Path.read_bytes
        for entry in ('controller','loader'):
            target_dir.mkdir()
            target=target_dir/'generic_common.py'
            target.write_bytes((outside/'generic_common.py').read_bytes())
            item=common.pin_file(target)
            held=target_dir.with_name('held-'+entry)
            def substitute():
                if not held.exists():
                    target_dir.rename(held)
                    target_dir.symlink_to(outside,target_is_directory=True)
            def path_read(path):
                if path==target: substitute()
                return original_read(path)
            def at_open(name,flags,*args,**kwargs):
                if name==target_dir.name and kwargs.get('dir_fd') is not None: substitute()
                return original_open(name,flags,*args,**kwargs)
            with patch.object(sl,'__file__',str(target_dir/'generic_source_loader.py')):
                loader=sl.SourceLoader({**common.Reader().read(parent.B1_LOCK)['modules'],'generic_common':item})
            with patch.object(os,'open',at_open),patch.object(Path,'read_bytes',path_read):
                with self.subTest(entry=entry),self.assertRaises((ValueError,OSError)):
                    if entry=='controller': cli.read_source(str(target),item['sha256'])
                    else: loader.load('generic_common')
            self.assertEqual(loader.executed,[])
            target_dir.unlink()
        b1,r2=(common.Reader().read(p) for p in (parent.B1_LOCK,parent.R2_LOCK))
        loader=sl.SourceLoader(b1['modules'])
        reads=[]
        def observe(name,flags,*args,**kwargs):
            if name=='SOURCE_LOCK.json':
                self.assertTrue(flags & os.O_NOFOLLOW and kwargs.get('dir_fd') is not None)
                reads.append(name)
            return original_open(name,flags,*args,**kwargs)
        with patch.object(os,'open',observe):
            loader.bind_predecessors(b1,r2)
        self.assertEqual(len(reads),2)

    def test_m3_locked_reservation_sync_sticky(self):
        install=self.tmp/'install'
        install.mkdir()
        store=isolated_seed_store(install)
        family=install/'families/main'
        cert,cp,controls=seed_fixture(self.tmp/'fixture')
        fsync=os.fsync
        observed=[]
        def failed_once(fd):
            if family.exists() and not observed and os.path.samestat(os.fstat(fd),family.parent.stat()):
                observed.append(True)
                raise OSError('single reservation-parent sync failure')
            return fsync(fd)
        with patch.object(os,'fsync',failed_once),self.assertRaisesRegex(OSError,'single reservation'):
            store._seed_verified(family,cp,cert,controls)
        self.assertEqual(observed,[True])
        self.assertTrue((family/'INTEGRITY_FAILED.json').is_file())
        self.assertFalse((family/'FAMILY.json').exists())
        self.assertFalse((family/'COLD_READBACK.json').exists())

    def test_t3_m1_bad_optional_deadline_before_freeze(self):
        engine,f,family,_=epoch_fixture(self.tmp)
        for value in (True,'soon',float('inf'),float('nan'),None):
            with self.subTest(value=value),self.assertRaises(ValueError):
                engine.freeze_epoch(family,dict(f,_invocation_deadline=value),f['base_context'],'first',1)
            self.assertEqual(list((family/'batches').iterdir()),[])
            self.assertFalse((family/'INTEGRITY_FAILED.json').exists())
        for extension in (f,dict(f,_invocation_deadline=0)):
            self.assertEqual(engine._family(family,extension),family)

class EntryTests(TemporaryCase):
    def setUp(self):
        super().setUp()
        self.install=self.tmp/'deploy'
        self.install.mkdir()
        self.script=self.install/'generic_controller.py'
        for name in (*MODULES,'generic_controller'):
            shutil.copyfile(ROOT/(name+'.py'),self.install/(name+'.py'))
        self.b1=common.Reader().read(parent.B1_LOCK)
        self.r2=common.Reader().read(parent.R2_LOCK)
        self.selfpin=common.pin_file(self.script)
        self.lockpath=self.install/'SOURCE_LOCK.json'
        self.deliverypath=self.install/'DELIVERY.json'
        self.lock=dict(schema='cell06_generic_source_lock_v1',controller=self.selfpin,python=cli.PYTHON,
                       required_flags=['-I','-B'],modules={**self.b1['modules'],**{n:common.pin_file(self.install/(n+'.py')) for n in MODULES}},
                       inputs=self.b1['inputs'],predecessors=[parent.B1_LOCK,parent.R2_LOCK])
        self.reset()
        self.sentinel=self.tmp/'provider'
        self.sentinel.write_text('preserve')
        self.state=(self.sentinel.stat().st_ino,self.sentinel.stat().st_mtime_ns)
        self.family=self.install/'families/main'
    def reset(self):
        self.lp=write(self.lockpath,self.lock)
        self.hostpin=write(self.install/'HOST_REPORT.json',{'scope':'synthetic delivery host'})
        self.dp=write(self.deliverypath,dict(schema='cell06_generic_delivery_v1',source_lock=self.lp,
            host=self.hostpin,members=common.unique([self.selfpin,self.lp,self.hostpin]),formal_acceptance=False))
    def invoke(self,command='check-bootstrap',*,replace=None,extra=(),args=None,wrapper=None,flags=('-I','-B')):
        options={'--controller-sha256':self.selfpin['sha256'],'--source-lock-file':str(self.lockpath),'--source-lock-sha256':self.lp['sha256']}
        if command!='check-bootstrap': options['--delivery-sha256']=self.dp['sha256']
        options.update(replace or {})
        argv=[command,*[v for kv in options.items() for v in kv],*extra] if args is None else args
        prefix=['-c',wrapper,str(self.script)] if wrapper else [str(self.script)]
        p=subprocess.run([cli.PYTHON['path'],*flags,*prefix,*argv],cwd=self.tmp,env=dict(os.environ,PYTHONPATH=str(self.tmp)),
                         stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,timeout=15)
        self.assertEqual(self.sentinel.read_text(),'preserve')
        self.assertEqual(self.state,(self.sentinel.stat().st_ino,self.sentinel.stat().st_mtime_ns))
        return p
    def reject(self,needle,*args,**kwargs):
        result=self.invoke(*args,**kwargs)
        self.assertNotEqual(result.returncode,0,result.stdout)
        self.assertIn(needle,result.stderr)
        return result
    def test_external_self_lock_flags_runtime_and_closure_before_local_exec(self):
        bomb=self.install/'generic_source_loader.py'
        bomb.write_text("raise AssertionError('UNVERIFIED LOADER EXECUTED')")
        self.lock['modules']['generic_source_loader']=common.pin_file(bomb)
        self.reset()
        for key in ('--controller-sha256','--source-lock-sha256'):
            self.reject('identity',replace={key:'e'*64})
        self.reject('pinned Python',flags=('-B',))
        for key,value in [('python',{**cli.PYTHON,'bytes':4}),('inputs',[]),
                          ('modules',{**self.lock['modules'],'shape_parent':self.lock['modules']['generic_parent']}),
                          ('modules',{**self.lock['modules'],'fixture':self.selfpin}),
                          ('predecessors',[])]:
            original=self.lock[key]
            self.lock[key]=value
            self.reset()
            with self.subTest(field=key):
                result=self.invoke()
                self.assertNotEqual(result.returncode,0)
                self.assertNotIn('UNVERIFIED LOADER EXECUTED',result.stderr)
            self.lock[key]=original
        self.reset()
        (self.install/'generic_engine.py').write_text('changed before bootstrap')
        self.reject('identity')
    def test_matching_pyc_modules_and_cwd_are_ignored(self):
        target=self.install/'generic_parent.py'
        raw=target.read_bytes()
        state=target.stat()
        corrupt=b"raise AssertionError('private bytecode took precedence')\n"
        target.write_bytes(corrupt.ljust(len(raw),b' '))
        os.utime(target,ns=(state.st_atime_ns,state.st_mtime_ns))
        py_compile.compile(str(target),doraise=True,invalidation_mode=py_compile.PycInvalidationMode.TIMESTAMP)
        target.write_bytes(raw)
        os.utime(target,ns=(state.st_atime_ns,state.st_mtime_ns))
        (self.tmp/'generic_engine.py').write_text("raise AssertionError('ambient source took precedence')")
        wrap="""import runpy,sys,types
sys.modules['generic_common']=types.ModuleType('ambient_generic_common')
sys.modules['generic_source_loader']=types.ModuleType('ambient_loader')
sys.argv=sys.argv[1:]
runpy.run_path(sys.argv[0],run_name='__main__')"""
        result=self.invoke(wrapper=wrap)
        self.assertEqual(result.returncode,0,result.stderr)
        self.assertEqual(json.loads(result.stdout)['status'],'SOURCE_BOOTSTRAP_ONLY')
        self.assertFalse((self.install/'EXECUTION.lock').exists())
    def test_duplicate_unknown_fixture_args_and_no_producer(self):
        for extra in (['--controller-sha256',self.selfpin['sha256']],['--fixture','1'],['--count','1'],['--delivery-sha256',self.dp['sha256']]):
            with self.subTest(extra=extra): self.reject('option',extra=extra)
        self.reject('command',args=['next'])
        self.reject('option','run')
        self.assertFalse(self.family.exists())
    def test_symlink_or_busy_execution_lock(self):
        lock=self.install/'EXECUTION.lock'
        args={'--certificate':str(self.install/'certificates/c.json'),'--certificate-sha256':'e'*64,'--family':str(self.family)}
        lock.symlink_to(self.sentinel)
        self.reject('EXECUTION.lock','seed',replace=args)
        lock.unlink()
        with lock.open('xb') as f:
            fcntl.flock(f,fcntl.LOCK_EX|fcntl.LOCK_NB)
            self.reject('temporarily unavailable','seed',replace=args)
        self.assertFalse(self.family.exists())
    def test_nested_exec_compile_require_registered_bytes(self):
        for call in ("exec('x=1',{})","compile('x=1',__file__,'exec')"):
            src=self.install/'generic_parent.py'
            src.write_text(call)
            self.lock['modules']['generic_parent']=common.pin_file(src)
            self.reset()
            with self.subTest(call=call):
                result=self.invoke()
                self.assertNotEqual(result.returncode,0)
                self.assertRegex(result.stderr,'[Uu]nregistered|[Nn]ested compile')
    def test_public_command_guard_and_fresh_read_only_authority(self):
        # Install a test-only, externally locked delegate which records the
        # guard observation in its exception. No process or provider is opened.
        fake=self.install/'generic_parent.py'
        original=fake.read_bytes()
        certpath=self.install/'certificates/c.json'
        for command in ('collect-parent','seed'):
            observed="import sys\nsys.audit('subprocess.Popen','forbidden',[],None,{})"
            if command=='collect-parent':
                fake.write_bytes(original+("\ndef collect_b1_parent(ip,loader):\n    "+observed.replace('\n','\n    ')+"\n").encode())
                options={'--input-contract':parent.INPUT['path'],'--input-contract-sha256':parent.INPUT['sha256'],'--output':str(certpath)}
            else:
                fake.write_bytes(original+("\ndef collect_b1_parent(ip,loader):\n    "+observed.replace('\n','\n    ')+"\n").encode())
                certpath.parent.mkdir(exist_ok=True)
                cp=write(certpath,dict(schema=parent.CERT_SCHEMA,protocol=parent.GENERIC_PROTOCOL,input_contract=parent.INPUT))
                options={'--certificate':str(certpath),'--certificate-sha256':cp['sha256'],'--family':str(self.family)}
            self.lock['modules']['generic_parent']=common.pin_file(fake)
            self.reset()
            result=self.invoke(command,replace=options)
            self.assertNotEqual(result.returncode,0)
            self.assertRegex(result.stderr,'Read-only parent reader|Process forbidden')
            self.assertFalse(self.family.exists())

    def test_delivery_refused_before_first_private_compile(self):
        wrapper="""import os,runpy,sys
sys.argv=sys.argv[1:]
private={os.path.join(os.path.dirname(sys.argv[0]),n+'.py') for n in ('generic_source_loader','generic_common','generic_parent','generic_engine')}
def trace(event,args):
    if (event=='compile' and args[1] in private) or (event=='exec' and args[0].co_filename in private):
        print('PRIVATE_CODE_OBSERVED',file=sys.stderr)
    if event in ('subprocess.Popen','os.system','os.posix_spawn'):
        raise AssertionError('unexpected producer')
sys.addaudithook(trace)
runpy.run_path(sys.argv[0],run_name='__main__')"""
        args={'--input-contract':str(self.sentinel),'--input-contract-sha256':common.pin_file(self.sentinel)['sha256'],
              '--output':str(self.install/'certificates/none.json')}
        contents=common.Reader().read(self.dp)
        wrong_dp=write(self.deliverypath,{**contents,'source_lock':self.selfpin})
        for sha in ('e'*64,wrong_dp['sha256']):
            with self.subTest(sha=sha):
                res=self.invoke('collect-parent',wrapper=wrapper,replace={**args,'--delivery-sha256':sha})
                self.assertNotEqual(res.returncode,0)
                self.assertNotIn('PRIVATE_CODE_OBSERVED',res.stderr)
                self.assertFalse((self.install/'EXECUTION.lock').exists())
                self.assertFalse((self.install/'certificates').exists())
        del contents['host']
        missing_host=write(self.deliverypath,contents)
        res=self.invoke('collect-parent',wrapper=wrapper,replace={**args,'--delivery-sha256':missing_host['sha256']})
        self.assertNotEqual(res.returncode,0)
        self.assertNotIn('PRIVATE_CODE_OBSERVED',res.stderr)
        self.assertFalse((self.install/'EXECUTION.lock').exists())
        control=self.invoke(wrapper=wrapper)
        self.assertEqual(control.returncode,0,control.stderr)
        self.assertIn('PRIVATE_CODE_OBSERVED',control.stderr)

    def test_duplicate_delivery_pins_require_integer_byte_counts(self):
        good=common.Reader().read(self.dp)
        with patch.object(cli,'ROOT',self.install):
            def check(value):
                dp=write(self.deliverypath,value)
                return cli.production_delivery({'--source-lock-file':str(self.lockpath),'--source-lock-sha256':self.lp['sha256'],
                                                '--delivery-sha256':dp['sha256']})
            self.assertEqual(check(good)[1],good)
            for field in ('source_lock','host'):
                with self.subTest(field=field):
                    bad=copy.deepcopy(good)
                    bad[field]['bytes']=float(bad[field]['bytes'])
                    with self.assertRaises(ValueError):
                        check(bad)

    def test_wrong_delivery_and_actual_contract_before_collection(self):
        output=self.install/'certificates/c.json'
        args={'--input-contract':str(self.sentinel),'--input-contract-sha256':common.pin_file(self.sentinel)['sha256'],'--output':str(output)}
        self.reject('identity','collect-parent',replace={**args,'--delivery-sha256':'0'*64})
        self.reject('actual input contract','collect-parent',replace=args)
        self.assertFalse(output.exists())

    def test_bound_family_child_corruption_sticky(self):
        self.family.parent.mkdir(mode=0o700)
        self.family.mkdir(mode=0o700)
        stage=self.family/'batches/first'
        stage.mkdir(parents=True)
        fp=write(self.family/'FAMILY.json',{'value':'before'})
        pp=common.pin_file(self.sentinel)
        bp=write(stage/'BATCH.json',dict(family=fp,parent_context=pp))
        (self.family/'FAMILY.json').write_text('different after batch anchored it')
        args={'--epoch-directory':str(stage),'--family-sha256':fp['sha256'],'--batch-sha256':bp['sha256'],'--parent-sha256':pp['sha256']}
        self.reject('identity','run',replace=args)
        self.assertTrue((self.family/'INTEGRITY_FAILED.json').is_file())
        self.assertFalse(list(stage.glob('**/COMMAND.json')))

    def test_synthetic_family_cannot_authorize_a_public_run(self):
        self._run_with_probe_engine(False)

    def test_run_deadline_wiring_uses_bootstrap_clock(self):
        self._run_with_probe_engine(True)

    def _run_with_probe_engine(self, probe_authority):
        # The locked synthetic engine stops at the run API. A later monotonic
        # clock forces a different result if the dispatcher restarts the budget.
        if probe_authority:
            fake_parent=self.install/'generic_parent.py'
            fake_parent.write_bytes(fake_parent.read_bytes()+b"\ndef verify_family_authority(f): pass  # isolated process-wiring probe\n")
            self.lock['modules']['generic_parent']=common.pin_file(fake_parent)
        fake=self.install/'generic_engine.py'
        fake.write_bytes(fake.read_bytes()+b"""
def run_batch(stage,extension,batch):
    assert extension['_invocation_deadline']==3670, extension['_invocation_deadline']
    assert set(extension)-set(Reader().read(extension['_anchor']))=={'_anchor','_invocation_deadline'}
    assert set(batch)-set(Reader().read(batch['_anchor']))=={'_anchor'}
    raise BudgetDeferred('host post-entry checkpoint')
""")
        self.lock['modules']['generic_engine']=common.pin_file(fake)
        self.reset()
        self.family.parent.mkdir(mode=0o700)
        self.family.mkdir(mode=0o700)
        stage=self.family/'batches/first'
        stage.mkdir(parents=True)
        with patch.object(cli,'ROOT',self.install),patch.object(cli,'__file__',str(self.script)):
            _,_,pins=cli.bootstrap({'--controller-sha256':self.selfpin['sha256'],'--source-lock-file':str(self.lockpath),'--source-lock-sha256':self.lp['sha256']})
        controls=common.unique([*pins,self.dp,self.selfpin,self.lp,self.hostpin])
        pp=write(self.family/'BASE_CONTEXT.json',{})
        data=dict(schema='cell06_generic_independent_family_v1',family_root=str(self.family),protocol=parent.GENERIC_PROTOCOL,
                  code_pins=controls,environment={'sysroot':'/synthetic'},active_failed_releases=[],maximum_batch_size=8,concurrency=1,
                  rss_gib=12,wall_seconds=2400,outer_limits=dict(memory_mb=13107,timeout_seconds=3600,cpu_threads=1),
                  base_context=pp,lean_path=str(self.family/'objects'),formal_acceptance=False,**dict.fromkeys(parent.FALSE_FLAGS,False))
        fp=write(self.family/'FAMILY.json',data)
        bp=write(stage/'BATCH.json',dict(schema='cell06_generic_atomic_epoch_v1',family=fp,protocol=parent.GENERIC_PROTOCOL,
                parent_context=pp,epoch_name='first',formal_acceptance=False,P2_6_complete=False,concurrency=1,
                global_validation_scope='batch_boundary',failure_policy='atomic_all_declared_owners',normal_success_recompile_allowed=False,
                environment_sha256=parent.env_hash(parent.actual_env(stage,data))))
        args={'--epoch-directory':str(stage),'--family-sha256':fp['sha256'],'--batch-sha256':bp['sha256'],'--parent-sha256':pp['sha256']}
        wrapper="""import sys,time,runpy
seen=[]
def clock():
    seen.append(1)
    return 100 if len(seen)==1 else 1600
time.monotonic=clock
sys.argv=sys.argv[1:]
runpy.run_path(sys.argv[0],run_name='__main__')"""
        result=self.invoke('run',replace=args,wrapper=wrapper)
        if not probe_authority:
            self.assertNotEqual(result.returncode,0)
            self.assertTrue((self.family/'INTEGRITY_FAILED.json').is_file())
            self.assertFalse(list(stage.glob('**/COMMAND.json')))
            return
        self.assertEqual(result.returncode,0,result.stderr)
        self.assertEqual(json.loads(result.stdout)['status'],'UNSTARTED_MODE_DEFERRED')
        self.assertFalse(list(stage.glob('**/COMMAND.json')))

    def test_wrong_family_batch_parent_refs_counts_and_names_nonsticky(self):
        self.family.mkdir(mode=0o700,parents=True)
        stage=self.family/'batches/first'
        stage.mkdir(parents=True)
        fp=write(self.family/'FAMILY.json',{'code_pins':[self.lp,self.dp],'base_context':common.pin_file(self.sentinel)})
        bp=write(stage/'BATCH.json',{'family':fp,'parent_context':common.pin_file(self.sentinel)})
        run={'--epoch-directory':str(stage),'--family-sha256':fp['sha256'],'--batch-sha256':bp['sha256'],'--parent-sha256':common.pin_file(self.sentinel)['sha256']}
        for key in ('--family-sha256','--batch-sha256','--parent-sha256'):
            with self.subTest(key=key): self.reject('identity','run',replace={**run,key:'e'*64})
        freeze={'--family':str(self.family),'--family-sha256':fp['sha256'],'--parent-context':str(self.sentinel),
                '--parent-sha256':common.pin_file(self.sentinel)['sha256'],'--epoch':'second','--count':'1'}
        for key,value in (('--epoch','../bad'),('--count','0'),('--count','01')):
            with self.subTest(key=key): self.reject('epoch','freeze',replace={**freeze,key:value})
        self.assertFalse((self.family/'INTEGRITY_FAILED.json').exists())
        self.assertEqual(list(stage.iterdir()),[stage/'BATCH.json'])

class ColdAuthorityTests(TemporaryCase):
    def test_fixed_metadata_projection_and_mutual_substitutions(self):
        from contextlib import ExitStack
        from generic_host_fixture import post_seed_authority_fixture
        engine,p,family,original,cert,ip,fixed,evidence=post_seed_authority_fixture(self.tmp)
        c,install=engine.c,family.parents[1]
        fp=family/'FAMILY.json'
        cp=Path(original['certificate']['path'])
        controls=original['code_pins']
        actual_freeze=engine.freeze_epoch
        class Modules:
            def load(self,name):
                return {'generic_engine':engine,'generic_parent':p}[name]
        def dispatch(f):
            anchor=write(fp,f)
            opts={'--family':str(family),'--family-sha256':anchor['sha256'],'--parent-context':f['base_context']['path'],
                  '--parent-sha256':f['base_context']['sha256'],'--count':'1','--epoch':'explicit'}
            return cli.operate('freeze',opts,c,Modules(),controls,[],0)
        # Only installation root and separately fixed source-policy data vary in this host installation.
        # The validator, argument binding, sticky boundary and layout functions are the real implementations.
        history_sha=hashlib.sha256(b'[]').hexdigest()
        with ExitStack() as stack:
            for module,key,val in ((cli,'ROOT',install),(p,'ROOT',install),(p,'INPUT',ip),(p,'FIXED',fixed),
                                  (p,'EVIDENCE_EXPECTED',evidence),(p,'HISTORY_SHA',history_sha)):
                stack.enter_context(patch.object(module,key,val,create=True))
            freeze=stack.enter_context(patch.object(engine,'freeze_epoch',return_value={'host_checkpoint':True}))
            self.assertEqual(dispatch(original)['status'],'BATCH_FROZEN')
            self.assertEqual(freeze.call_count,1)
            alias=cp.with_name('linked.json')
            os.link(cp,alias)
            freeze.reset_mock()
            try:
                with self.assertRaisesRegex(ValueError,'independent certificate'):
                    dispatch(original)
                freeze.assert_not_called()
            finally:
                alias.unlink()
                if (family/'INTEGRITY_FAILED.json').exists(): (family/'INTEGRITY_FAILED.json').unlink()
            for kind in ('provenance','selected-copy','oldData','Rows','Shape','runtime','environment','tail','G','D','controls',
                         'native','raw','source','baseline','transport','cert-path','typed-revalidation','audit-certificate-bytes','audit-contract-bytes','cert-evidence'):
                with self.subTest(kind=kind):
                    f=copy.deepcopy(original)
                    proposal=copy.deepcopy(cert)
                    if kind=='provenance':
                        f['base_catalog'][parent.ROWS]['original_accepted_entry']['origin']='invented'
                    elif kind=='selected-copy':
                        f['base_catalog'][parent.ROWS]['selected_object']=f['base_catalog'][parent.SHAPE]['selected_object']
                    elif kind in ('oldData','Rows','Shape'):
                        owner={'Rows':parent.ROWS,'Shape':parent.SHAPE,'oldData':sorted(parent.OLD)[0]}[kind]
                        for ledger in (f['all_mode_barriers'],proposal['all_mode_barriers']):
                            row=next(r for r in ledger if r['module']==owner)
                            if kind=='oldData': row['old_data_forbidden']=False
                            else: row['original_mode_records'][0]['marker']=f['certificate']
                    elif kind in ('runtime','environment','tail'):
                        for obj in (proposal,f):
                            if kind=='runtime': obj['runtime']['lean']=obj['runtime']['leanchecker']
                            elif kind=='environment': obj['environment']['sysroot']='/incorrect'
                            else: obj['lean_path']+=':/incorrect'
                    elif kind=='G': proposal['b1_physical_G'].pop()
                    elif kind=='D': f['authority_D_anchors'].pop()
                    elif kind=='controls': f['code_pins']=f['code_pins'][:-1]
                    elif kind=='native': f['native_artifacts'][0]=f['native_artifacts'][1]
                    elif kind=='raw': f['raw_copies'].reverse()
                    elif kind=='source': f['project_sources'][parent.ROWS]=f['project_sources'][parent.SHAPE]
                    elif kind=='baseline': f['base_global_inputs']=f['all_mode_barriers_manifest']
                    elif kind=='transport': f['copy_map'][0]['logical']=f['copy_map'][1]['logical']
                    elif kind=='typed-revalidation': f['certificate_revalidation']['executor_calls']=False
                    elif kind=='cert-evidence': proposal['evidence_pins'].pop()
                    # Re-issue a coherent replacement certificate, plus its family-issued references.
                    path=cp if kind!='cert-path' else self.tmp/'external-certificate.json'
                    newcp=write(path,proposal) if proposal!=cert or kind=='cert-path' else original['certificate']
                    f['certificate']=newcp
                    f['certificate_revalidation']['source_certificate']=newcp
                    if kind in ('audit-certificate-bytes','audit-contract-bytes'):
                        field='source_certificate' if kind=='audit-certificate-bytes' else 'input_contract'
                        audit_pin=dict(f['certificate_revalidation'][field])
                        audit_pin['bytes']=float(audit_pin['bytes'])
                        f['certificate_revalidation'][field]=audit_pin
                    freeze.reset_mock()
                    try:
                        with self.assertRaises((ValueError,OSError,KeyError)):
                            dispatch(f)
                        freeze.assert_not_called()
                        self.assertTrue((family/'INTEGRITY_FAILED.json').is_file())
                        self.assertFalse(list(family.glob('batches/**/COMMAND.json')))
                    finally:
                        # Reset only the disposable synthetic fixture between independent attacks.
                        if (family/'INTEGRITY_FAILED.json').exists(): (family/'INTEGRITY_FAILED.json').unlink()
                        cp.write_text(json.dumps(cert,ensure_ascii=False,allow_nan=False,separators=(',',':'))+'\n')

            # Change the genuine-certificate family's inherited provenance, then
            # reissue every dependent new-family pin without changing old bytes.
            damaged=copy.deepcopy(original)
            base_path=Path(original['base_context']['path'])
            gpath=Path(original['base_global_inputs']['path'])
            cold_path=Path(original['cold_readback']['path'])
            saved={path:path.read_bytes() for path in (base_path,gpath,cold_path)}
            try:
                damaged['base_catalog'][parent.ROWS]['original_accepted_entry']['origin']='invented'
                base=common.strict_json(saved[base_path])
                base['project_closure']=damaged['base_catalog']
                newbase=write(base_path,base)
                def replace_base(rows):
                    return [newbase if pin==original['base_context'] else pin for pin in rows]
                damaged['base_context']=newbase
                damaged['authority_D_anchors']=replace_base(original['authority_D_anchors'])
                baseline=replace_base(common.strict_json(saved[gpath]))
                newg=write(gpath,baseline)
                damaged['base_global_inputs']=newg
                cold=common.strict_json(saved[cold_path])
                cold.update(baseline=newg,**common.map_summary([*baseline,newg]))
                damaged['cold_readback']=write(cold_path,cold)
                freeze.reset_mock()
                freeze.side_effect=actual_freeze
                with self.assertRaisesRegex(ValueError,'Complete cold FAMILY projection'):
                    dispatch(damaged)
                freeze.assert_not_called()
                self.assertTrue((family/'INTEGRITY_FAILED.json').is_file())
                self.assertFalse(any((family/'batches').iterdir()))
            finally:
                for path,data in saved.items(): path.write_bytes(data)
                if (family/'INTEGRITY_FAILED.json').exists(): (family/'INTEGRITY_FAILED.json').unlink()
            # Genuine metadata goes through the public dispatcher and real freezer.
            self.assertEqual(dispatch(original)['status'],'BATCH_FROZEN')
            self.assertTrue((family/'batches/explicit/BATCH.json').is_file())
            self.assertFalse(list(family.glob('batches/**/COMMAND.json')))

if __name__=='__main__':
    unittest.main(verbosity=2)
