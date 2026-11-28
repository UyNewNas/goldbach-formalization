"""Host-only regression tests. Synthetic authority never enters the external CLI."""
import copy
import os
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from generic_host_fixture import assemble, pin, record, PROTOCOL, SHAPE, ROWS, OLD, MODES

class ParentTests(unittest.TestCase):
    def setUp(self):
        self.assertTrue((ROOT/'generic_parent.py').is_file(), 'missing generic parent bridge')
        import generic_parent
        self.p = generic_parent
        self.a,self.f,self.b,self.s,self.ctx,self.records,self.can,self.qa = assemble()

    def context(self):
        return self.p.validate_context(self.a,self.f,self.b,self.s,self.ctx,self.records,self.can)

    def test_b1_schema_bridge(self):
        self.assertEqual(self.context(),self.ctx['project_closure'])
        for key in ('accepted_parent','qualified_parent'):
            with self.subTest(key=key),self.assertRaises(ValueError):
                self.p.validate_context(self.a,self.f,self.b,self.s,{**self.ctx,key:pin('other')},self.records,self.can)
        with self.assertRaises(ValueError):
            self.p.validate_input_contract({'schema':'shape_b1_authority_contract_v1'})

    def test_context_seal_review_transplant(self):
        self.p.review_header(self.qa,self.a,self.f)
        for key in ('context','seal','family','batch','accepted_parent','formal_acceptance','counts','status'):
            with self.subTest(key=key),self.assertRaises(ValueError):
                self.p.review_header({**self.qa,key:False},self.a,self.f)
        for key in ('family','batch','parent_context','pending_mode_receipts'):
            with self.subTest(key=key),self.assertRaises(ValueError):
                self.p.validate_context(self.a,self.f,self.b,{**self.s,key:None},self.ctx,self.records,self.can)

    def test_missing_shape_or_extra_owner(self):
        for extra in (None,'ImbalancedChen.Unaccepted'):
            bad=copy.deepcopy(self.ctx)
            if extra: bad['project_closure'][extra]=bad['project_closure'][SHAPE]
            else: del bad['project_closure'][SHAPE]
            with self.assertRaises(ValueError):
                self.p.validate_context(self.a,self.f,self.b,self.s,bad,self.records,self.can)
        bad=copy.deepcopy(self.ctx)
        bad['project_closure'][ROWS]['source']=pin('unrelated')
        with self.assertRaises(ValueError):
            self.p.validate_context(self.a,self.f,self.b,self.s,bad,self.records,self.can)

    def test_original_identity_not_physical_alias(self):
        original=pin('original-command'); alias={**original,'path':'/synthetic/alias'}
        row=dict(logical=original,physical=alias,original_identity_preserved=True,independent_inode=True)
        self.assertEqual(self.p.original_ref(alias,[row]),original)
        with self.assertRaises(ValueError): self.p.original_ref(alias,[{**row,'logical':pin('different')}])
        with self.assertRaises(ValueError): self.p.original_ref(alias,[row,{**row,'logical':alias}])

    def test_allmode1643_rows3_shape3_oldData2(self):
        base=[dict(module=n,forbidden_modes=MODES,status='original_pending_three_modes_forbidden' if n==ROWS else 'accepted_membership_forbidden',
                   **({'old_data_forbidden':True} if n in OLD else {}),
                   **({'original_mode_records':[record(m,ROWS) for m in MODES]} if n==ROWS else {})) for n in self.f['base_catalog']]
        catalog=dict(self.f['base_catalog'])
        for i in range(1642-len(base)):
            name='ImbalancedChen.SyntheticMember'+str(i)
            catalog[name]={}
            base.append(dict(module=name,status='accepted_membership_forbidden',forbidden_modes=list(MODES)))
        rows=self.p.barrier_union(base,catalog,self.records)
        self.assertEqual(len(rows),1643)
        self.assertEqual(rows[:-1],base)
        self.assertEqual(rows[-1]['original_mode_records'],self.records)
        self.assertTrue(all(x['forbidden_modes']==MODES for x in rows))
        for change in ('old','rows','mode'):
            bad=copy.deepcopy(base)
            if change=='old': bad[1]['old_data_forbidden']=False
            if change=='rows': bad[0]['original_mode_records'].pop()
            if change=='mode': bad[2]['forbidden_modes']=['normal']
            with self.assertRaises(ValueError): self.p.barrier_union(bad,catalog,self.records)

    def test_old_selector_pin_or_domain_omission(self):
        spec=dict(protocol=PROTOCOL,family=self.a['b1_family'],parent_context=self.f['base_context'],baseline=pin('baseline'),
                  prefix_inputs=[self.f['base_context']],batch_static=[pin('helper'),pin('whitelist'),pin('cold')])
        args=(self.a['b1_family'],self.a['b1_batch'],pin('selector'),spec['baseline'],self.f['base_context'],spec['batch_static'])
        items=self.p.selector_union(spec,[pin('raw'),pin('old-object')],*args)
        expected=self.p.map_summary(items)
        for key in ('batch_static','prefix_inputs','baseline','family','parent_context'):
            with self.subTest(key=key),self.assertRaises(ValueError):
                self.p.selector_union({**spec,key:[]},[pin('raw'),pin('old-object')],*args)
        with self.assertRaises(ValueError): self.p.require_map(items[:-1],expected)

    def test_helper_substitution_before_load(self):
        from generic_source_loader import SourceLoader, LEGACY, R2
        pins={name:pin(name) for name in LEGACY}
        for name in sorted(LEGACY):
            loader=SourceLoader({**pins,name:pin('substitution')})
            with self.assertRaises(ValueError):
                loader.bind_predecessors({'modules':pins},{'modules':{k:pins[k] for k in R2}})
            self.assertEqual(loader.executed,[])
            with self.assertRaises(ValueError): loader.load(name)
        loader=SourceLoader(pins)
        with self.assertRaises(ValueError): loader.load('shape_parent')
        # Two internally consistent caller-invented dictionaries cannot authorize delegated code.
        with self.assertRaises(ValueError):
            loader.bind_predecessors({'modules':pins},{'modules':{k:pins[k] for k in R2}})
        self.assertEqual(loader.executed,[])

    def test_no_provider_write_or_process(self):
        from generic_common import ReadOnlyGuard, IntegrityError
        with tempfile.TemporaryDirectory(dir=ROOT/'task-evidence/task1') as directory:
            target=Path(directory)/'provider'
            with ReadOnlyGuard():
                with self.assertRaises(IntegrityError): target.write_bytes(b'bad')
                with self.assertRaises(IntegrityError): os.system('true')
                self.context()
            self.assertFalse(target.exists())

    def test_complete_triple_and_dynamic_shared_record(self):
        from generic_common import Reader
        from generic_source_loader import SourceLoader
        from generic_host_fixture import triple_fixture
        r=Reader()
        b1=r.read(self.p.B1_LOCK)
        r2=r.read(self.p.R2_LOCK)
        loader=SourceLoader(b1['modules'])
        loader.bind_predecessors(b1,r2)
        for corrupt in (None,'argv','local','validation','owned-import-count'):
            with self.subTest(corrupt=corrupt),tempfile.TemporaryDirectory(dir=ROOT/'task-evidence/task1') as tmp:
                args,delta=triple_fixture(tmp,loader,corrupt)
                if corrupt=='owned-import-count':
                    args[4]['owned_audit']['project_imports']+=1
                if corrupt:
                    with self.assertRaises(ValueError):
                        self.p.verify_triple(Reader(),loader,*args)
                else:
                    history,observed=self.p.verify_triple(Reader(),loader,*args)
                    self.assertEqual(observed,delta)
                    self.assertEqual(history[-1]['validated']['shared_occurrences'],1)

    def test_check_bootstrap_command_surface(self):
        import generic_controller
        opts=['--controller-sha256','a'*64,'--source-lock-file',str(ROOT/'SOURCE_LOCK.json'),'--source-lock-sha256','b'*64]
        self.assertEqual(set(generic_controller.options(['check-bootstrap',*opts])),set(opts[::2]))
        for argv in (['run',*opts],['check-bootstrap',*opts,'--fixture','yes'],['check-bootstrap',*opts,*opts[:2]]):
            with self.assertRaises(ValueError): generic_controller.options(argv)

class Task1Round1Tests(unittest.TestCase):
    schema='cell06_generic_readonly_b1_parent_certificate_v1'
    protocol='cell06_generic_same_graph_batch_global_boundary_v1'

    def payload(self):
        import generic_parent as p
        old=pin('old')
        new=pin('new')
        body={domain:[] for domain in p.G_DOMAINS}
        body.update(original_physical_G=[old],b1_physical_G=[new],original_global_expected=p.map_summary([old]),
                    b1_global_expected=p.map_summary([new]),parent_global_expected=p.map_summary([old,new]),
                    original_B1_mode_records=[{'identity':{'protocol':PROTOCOL}}])
        return body

    def test_public_certificate_envelope(self):
        import generic_parent as p
        from unittest.mock import Mock, patch
        # Only the outer constructor runs. Synthetic byte and verification doubles
        # provide its inputs and prevent all provider access.
        authority={k:pin(k) for k in p.FIELDS-{'schema','status'}}
        for k,sha in p.FIXED.items():
            authority[k]['sha256']=sha
        authority.update(schema='cell06_generic_b1_authority_contract_v1',status='REAL_REVIEWED_B1_1643_AUTHORITY')
        reader=Mock()
        reader.read.side_effect=[authority,dict(modules={},controller=pin('cli'),inputs=[],python=pin('python')),{}]
        cp=pin('synthetic-contract')
        body=self.payload()
        with patch.object(p,'INPUT',cp),patch.object(p,'Reader',return_value=reader),patch.object(p,'_collect_verified',return_value=body):
            certificate=p.collect_b1_parent(cp,Mock())
        self.assertEqual(certificate.get('protocol'),self.protocol)
        self.assertEqual(certificate.get('schema'),self.schema)
        self.assertEqual(certificate['original_B1_mode_records'],[{'identity':{'protocol':PROTOCOL}}])
        self.assertEqual(p.expand_parent_G(certificate),[pin('new'),pin('old')])

    def test_expander_requires_both_discriminators(self):
        import generic_parent as p
        cert=dict(self.payload(),schema=self.schema,protocol=self.protocol)
        self.assertEqual(p.expand_parent_G(cert),[pin('new'),pin('old')])
        for key in ('schema','protocol'):
            for value in (None,'foreign_version'):
                bad=dict(cert)
                if value is None:
                    del bad[key]
                else:
                    bad[key]=value
                with self.subTest(key=key,value=value),self.assertRaises(ValueError):
                    p.expand_parent_G(bad)

    def test_reject_alternate_predecessor_name_before_binding(self):
        import generic_parent as p
        from generic_source_loader import SourceLoader
        from generic_common import Reader
        pins=Reader().read(p.B1_LOCK)['modules']
        for name in ('alternate_parent','generic_parent'):
            with self.subTest(name=name),self.assertRaises(ValueError):
                SourceLoader({**pins,name:pins['shape_parent']})

    def test_reject_stdlib_alias_even_with_genuine_predecessors(self):
        import generic_parent as p
        from generic_source_loader import SourceLoader
        from generic_common import Reader, pin_file
        reader=Reader()
        b1,r2=reader.read(p.B1_LOCK),reader.read(p.R2_LOCK)
        domain={**b1['modules'],'generic_parent':pin_file(ROOT/'generic_parent.py')}
        loader=SourceLoader(domain)
        loader.bind_predecessors(b1,r2)
        self.assertEqual(loader.executed,[])
        with self.assertRaises(ValueError):
            SourceLoader({**domain,'json':b1['modules']['shape_parent']})

class SeedTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from generic_host_fixture import seed_fixture
        cls.scratch = tempfile.TemporaryDirectory(dir=ROOT/'task-evidence/task2')
        cls.addClassCleanup(cls.scratch.cleanup)
        cls.root = Path(cls.scratch.name)
        cls.cert, cls.cp, cls.controls = seed_fixture(cls.root)

    def setUp(self):
        from generic_host_fixture import isolated_seed_store
        from generic_common import Reader
        folder = tempfile.TemporaryDirectory(dir=self.root)
        self.addCleanup(folder.cleanup)
        self.store = isolated_seed_store(Path(folder.name))
        self.family = Path(folder.name)/'families/main'
        self.r = Reader()
        self.assertTrue(hasattr(self.store,'plan_seed'), 'missing independent seed implementation')

    def materialize(self):
        return self.store._seed_verified(self.family,self.cp,self.cert,self.controls)

    def test_copy_independent_inode_and_readback(self):
        fp=self.materialize()
        f=self.r.read(fp)
        copies=self.r.read(f['transport'])['rows']
        self.assertEqual(copies,f['copy_map'])
        for row in copies:
            src,dst=row['logical'],row['physical']
            self.assertFalse(os.path.samefile(src['path'],dst['path']))
            self.assertEqual(self.r.raw(src),self.r.raw(dst))
        sc=f['base_catalog'][SHAPE]
        self.assertEqual(sc['original_accepted_entry'],self.cert['project_closure'][SHAPE])
        self.assertEqual(sc['normal_success_artifact'],self.cert['original_B1_mode_records'][0]['object'])
        self.assertEqual(f['all_mode_barriers'],self.cert['all_mode_barriers'])
        self.assertFalse(f['formal_acceptance'])
        self.assertTrue(all(not self.r.read(f['base_context'])[k] for k in ('original_full_snapshot_verified','Cell06_integral_complete','P2_6_complete')))
        self.assertEqual((f['maximum_batch_size'],f['concurrency']),(8,1))
        self.assertEqual(f['lean_path'].split(':'),[str(self.family/'objects'),self.cert['lean_path'].split(':')[1]])
        self.assertEqual(f['runtime'],self.cert['runtime'])
        cold=self.r.read(f['cold_readback'])
        baseline=self.r.read(f['base_global_inputs'])
        from generic_common import map_summary
        self.assertEqual({k:cold[k] for k in ('files','bytes','map_sha256')},map_summary(baseline+[f['base_global_inputs']]))
        self.assertTrue(cold['actual_matched'])
        self.assertEqual(cold['checked_copy_map'],map_summary([row['physical'] for row in copies]))
        print('Synthetic cold inventory:',len(copies),'copies,',f['copy_map'][0]['role'],'first role,',
              cold['copy_upper_bytes'],'copy bytes,',cold['files'],'cold files,',cold['bytes'],'cold bytes')
        self.assertNotIn(fp,baseline)
        self.assertNotIn(f['cold_readback'],baseline)
        for item in [self.cp,*self.controls,self.cert['authority']['b1_seal'],self.cert['accepted_context']]:
            self.assertIn(item,baseline)

    def test1833_sources1643_objects555_native_no_unaccepted_object(self):
        plan=self.store.plan_seed(self.cert,self.family)
        self.assertEqual(set(plan['project_sources']),set(self.cert['project_sources']))
        self.assertEqual((len(plan['project_sources']),len(plan['base_catalog']),len(plan['native_artifacts']),
                          len(plan['restore_parent_objects']),len(plan['raw_copies'])),(1833,1643,555,1643,2))
        paths={r['physical']['path'] for r in plan['copies']}
        self.assertEqual({p for p in paths if p.startswith(str(self.family/'objects')+'/')},
                         {str(self.family/'objects'/(n.replace('.','/')+'.olean')) for n in self.cert['project_closure']}
                         |{str(self.family/'objects'/Path(pin['path']).relative_to(self.root/'provider/b1/objects'))
                           for pin in self.cert['native_artifacts']})
        self.assertIn(str(self.family/'evidence/b1/batches/shapeArraysB1/state/PRE-17.json'),paths)
        self.assertNotIn(self.cert['runtime']['lean']['path'],{r['logical']['path'] for r in plan['copies']})

    def test_declared_external_oleans_survive_full_cold_seed(self):
        try:
            family=self.r.read(self.materialize())
        except ValueError as error:
            self.fail(f'Declared external objects must survive the cold seed: {error}')
        objects=self.family/'objects'
        restore=self.family/'restore-parent'
        originals=self.root/'provider/b1/objects'
        native=family['native_artifacts']
        self.assertEqual(len(native),555)
        selected={Path(entry['selected_object']['path']).relative_to(objects) for entry in family['base_catalog'].values()}
        external={Path(item['path']).relative_to(objects) for item in native if item['path'].endswith('.olean')}
        self.assertEqual((len(selected),len(external)),(1643,515))
        self.assertTrue(selected.isdisjoint(external))
        self.assertEqual({p.relative_to(objects) for p in objects.rglob('*.olean')},selected | external)
        self.assertEqual({p.relative_to(restore) for p in restore.rglob('*.olean')},selected)
        self.assertEqual(set(family['restore_parent_objects']),set(self.cert['project_closure']))
        self.assertEqual(set(family['base_catalog']),set(self.cert['project_closure']))
        self.assertEqual(len(family['project_sources']),1833)
        self.assertEqual(len(family['raw_copies']),2)
        self.assertEqual(family['lean_path'].split(':'),[str(objects),*self.cert['lean_path'].split(':')[1:]])
        self.assertTrue(self.r.read(family['cold_readback'])['actual_matched'])
        rows=[row for row in self.r.read(family['transport'])['rows'] if row['role']=='native']
        self.assertEqual([row['logical'] for row in rows],self.cert['native_artifacts'])
        self.assertEqual([row['physical'] for row in rows],native)
        for src,dst in zip(self.cert['native_artifacts'],native,strict=True):
            path=objects/Path(src['path']).relative_to(originals)
            self.assertEqual(dst,dict(src,path=str(path)))
            self.assertFalse(path.samefile(src['path']))
            self.assertEqual(self.r.raw(src),self.r.raw(dst))

    def reject_native_plan(self, cert):
        with self.assertRaises(ValueError):
            self.store.plan_seed(cert,self.family)
        self.assertFalse(self.family.parent.exists())

    def with_native_pin(self,item):
        # Make the proposed logical pin independently present in the physical domain.
        import generic_parent as parent
        cert={**self.cert,'native_artifacts':[item,*self.cert['native_artifacts'][1:]],
              'catalog_pins':self.store.unique([*self.cert['catalog_pins'],item])}
        cert['parent_global_expected']=self.store.map_summary(i for key in parent.G_DOMAINS for i in cert[key])
        return cert

    def test_native_ordinary_requires_exact_external_declaration(self):
        names=self.cert['external_modules']
        self.reject_native_plan(dict(self.cert,external_modules=[n for n in names if n!='AnalyticNumberTheory']
                                     + ['AnalyticNumberTheory.Additive']))
        # An external declaration can share a textual prefix at the transport boundary.
        peer='ImbalancedChen.ExternalLibrary'
        item=dict(self.cert['native_artifacts'][0],path=str(self.root/'provider/b1/objects/ImbalancedChen/ExternalLibrary.olean'))
        proposal=dict(self.with_native_pin(item),external_modules=[*names,peer])
        planned=self.store.plan_seed(proposal,self.family)
        self.assertEqual(planned['native_artifacts'][0],dict(item,path=str(self.family/'objects/ImbalancedChen/ExternalLibrary.olean')))
        self.assertNotIn(peer,planned['base_catalog'])
        self.assertNotIn(peer,planned['restore_parent_objects'])

    def test_native_ordinary_refuses_unaccepted_project_even_when_declared_external(self):
        name='ImbalancedChen.Upcoming0'
        self.assertIn(name,self.cert['project_sources'])
        self.assertNotIn(name,self.cert['project_closure'])
        item=dict(self.cert['native_artifacts'][0],path=str(self.root/'provider/b1/objects/ImbalancedChen/Upcoming0.olean'))
        self.reject_native_plan(dict(self.with_native_pin(item),external_modules=[*self.cert['external_modules'],name]))

    def test_native_ordinary_refuses_accepted_selected_object_even_when_declared_external(self):
        item=self.cert['project_closure'][SHAPE]['selected_object']
        self.reject_native_plan(dict(self.with_native_pin(item),external_modules=[*self.cert['external_modules'],SHAPE]))

    def test_native_ordinary_requires_exact_component_path(self):
        item=self.cert['native_artifacts'][2]
        self.assertTrue(item['path'].endswith('/Mathlib/Synthetic/M0.olean'))
        dotted=item['path'].replace('/Mathlib/Synthetic/', '/Mathlib.Synthetic/')
        self.reject_native_plan(self.with_native_pin(dict(item,path=dotted)))
        escaped=item['path'].replace('/Mathlib/', '/Mathlib/../Mathlib/')
        self.reject_native_plan(dict(self.cert,native_artifacts=[dict(item,path=escaped),*self.cert['native_artifacts'][1:]]))

    def test_native_ordinary_refuses_duplicate_and_mismatched_parent_pin(self):
        pins=self.cert['native_artifacts']
        for item in (pins[1],dict(pins[0],sha256='0'*64),dict(pins[0],bytes=pins[0]['bytes']+1)):
            with self.subTest(item=item):
                self.reject_native_plan(dict(self.cert,native_artifacts=[item,*pins[1:]]))

    def test_oldphysical_q_B1_union_cannot_shrink(self):
        plan=self.store.plan_seed(self.cert,self.family)
        g=self.store.baseline_union(self.cert,plan['copies'],self.controls+[self.cp])
        expected=[self.cp,*self.controls,*self.cert['original_physical_G'],*self.cert['qualified_files'],
                  *self.cert['b1_physical_G'],*self.cert['authority_D_anchors'],*self.cert['evidence_pins'],
                  *self.cert['catalog_pins'],*[r['physical'] for r in plan['copies']]]
        by={r['path']:r for r in g}
        self.assertTrue(all(by.get(item['path'])==item for item in expected))
        for key in ('original_physical_G','qualified_files','b1_physical_G','evidence_pins'):
            with self.subTest(key=key),self.assertRaises(ValueError):
                self.store.baseline_union({**self.cert,key:[]},plan['copies'],self.controls)
        # A once-correct pin plus equal-length changed bytes must fail the actual cold pass.
        path=Path(self.cert['original_physical_G'][0]['path'])
        raw=path.read_bytes()
        try:
            path.write_bytes(bytes(b^1 for b in raw))
            with self.assertRaises(ValueError):
                self.materialize()
        finally:
            path.write_bytes(raw)
        self.assertTrue((self.family/'INTEGRITY_FAILED.json').is_file())
        self.assertFalse((self.family/'COLD_READBACK.json').exists())
        self.assertFalse((self.family/'FAMILY.json').exists())

    def test_seed_extra_file_emptydir_dirlink_sticky(self):
        from unittest.mock import patch
        import threading
        for kind in ('extra','emptydir','dirlink'):
            from generic_host_fixture import isolated_seed_store
            root=self.family.parents[1]/kind
            root.mkdir()
            store=isolated_seed_store(root)
            family=root/'families/main'
            original=store.validate_seed_namespace
            def inject(f,c,m):
                def outsider():
                    path=f/'unknown'
                    if kind=='extra': path.write_bytes(b'x')
                    elif kind=='emptydir': path.mkdir()
                    else: path.symlink_to(self.root,target_is_directory=True)
                t=threading.Thread(target=outsider)
                t.start()
                t.join()
                original(f,c,m)
            with self.subTest(kind=kind),patch.object(store,'validate_seed_namespace',side_effect=inject):
                with self.assertRaises(ValueError):
                    store._seed_verified(family,self.cp,self.cert,self.controls)
                self.assertTrue((family/'INTEGRITY_FAILED.json').is_file())
                self.assertTrue((family/'unknown').exists())
                self.assertFalse((family/'FAMILY.json').exists())
                with self.assertRaises((ValueError,FileExistsError)):
                    store._seed_verified(family,self.cp,self.cert,self.controls)

    def test_one_cold_seed_only(self):
        first=self.materialize()
        inode=Path(first['path']).stat().st_ino
        with self.assertRaises((ValueError,FileExistsError)):
            self.materialize()
        self.assertEqual(Path(first['path']).stat().st_ino,inode)
        self.r.check(first)
        self.assertFalse((self.family/'INTEGRITY_FAILED.json').exists())
        with self.assertRaises(ValueError):
            self.store.seed_family(self.family.parent/'other',self.cp,None,self.controls)

    def test_absolute_dirfd_no_provider_write(self):
        with self.assertRaises(ValueError):
            self.store.plan_seed(self.cert,Path('families/main'))
        with self.assertRaises(ValueError):
            self.store.plan_seed(self.cert,self.family/'..'/'main')
        provider=self.root/'provider'
        with self.assertRaises(ValueError):
            self.store.seed_family(provider/'families/main',self.cp,None,self.controls)
        self.family.parent.mkdir()
        self.family.symlink_to(provider,target_is_directory=True)
        with self.assertRaises(ValueError):
            self.materialize()
        self.assertFalse((provider/'INTEGRITY_FAILED.json').exists())
        self.family.unlink()
        self.family.mkdir()
        fd=os.open(provider,os.O_RDONLY|os.O_DIRECTORY)
        try:
            with self.store.SeedWriteGuard(self.family):
                with self.assertRaises(ValueError): os.mkdir('illegal',dir_fd=fd)
                with self.assertRaises(ValueError): os.open('illegal',os.O_CREAT|os.O_WRONLY,0o600,dir_fd=fd)
                with self.assertRaises(ValueError): os.open(str(self.family/'illegal'),os.O_CREAT|os.O_EXCL|os.O_WRONLY,0o600,dir_fd=fd)
                with self.assertRaises(ValueError): (provider/'illegal').write_bytes(b'x')
                with self.assertRaises(ValueError): os.system('true')
        finally:
            os.close(fd)
        self.assertFalse((provider/'illegal').exists())

    def test_space_copy_upper_plus2GiB(self):
        from unittest.mock import patch
        import shutil
        plan=self.store.plan_seed(self.cert,self.family)
        total=sum(row['logical']['bytes'] for row in plan['copies'])
        self.assertEqual(plan['copy_upper_bytes'],total)
        self.assertGreater(total,sum(p['bytes'] for p in self.cert['project_sources'].values()))
        free=total+2*1024**3
        self.store.require_copy_budget(total,free)
        with self.assertRaises(ValueError):
            self.store.require_copy_budget(total,free-1)
        with patch.object(shutil,'disk_usage',return_value=shutil._ntuple_diskusage(free,1,free-1)):
            with self.assertRaises(ValueError): self.materialize()
        self.assertFalse(self.family.exists())

    def test_certificate_identity_and_json_types_before_mutation(self):
        import generic_parent
        from types import SimpleNamespace
        loader=SimpleNamespace(load=lambda name: generic_parent)
        with self.assertRaisesRegex(ValueError,'production certificate identity'):
            self.store.seed_family(self.family,self.cp,loader,self.controls)
        self.assertFalse(self.family.exists())
        # This is the same pre-mutation comparison used following the one public reconstruction.
        self.assertTrue(hasattr(self.store,'_require_same_certificate'),'missing type-faithful certificate comparison')
        sample={'flags':[False,{'count':1,'ratio':1.0}]}
        self.store._require_same_certificate(sample,copy.deepcopy(sample))
        for bad in ({'flags':[0,{'count':1,'ratio':1.0}]},{'flags':[False,{'ratio':1.0,'count':True}]}):
            with self.subTest(bad=bad),self.assertRaises(ValueError):
                self.store._require_same_certificate(sample,bad)

    def test_prelinked_certificate_refused_before_reconstruction_or_cold_seed(self):
        from types import SimpleNamespace
        from unittest.mock import Mock
        input_pin=self.cert['input_contract']
        collect=Mock(return_value=self.cert)
        parent=SimpleNamespace(CERT_SCHEMA=self.cert['schema'],GENERIC_PROTOCOL=self.cert['protocol'],
                               INPUT=input_pin,collect_b1_parent=collect)
        loader=SimpleNamespace(load=lambda name: parent,pins={})
        certificate=Path(self.cp['path'])
        alias=self.family.parents[1]/'certificate-alias'
        os.link(certificate,alias)
        try:
            with self.assertRaisesRegex(ValueError,'independent certificate'):
                self.store.seed_family(self.family,self.cp,loader,self.controls)
            collect.assert_not_called()
            self.assertFalse(self.family.parent.exists())
            self.assertEqual(self.store.pin_file(alias),dict(self.cp,path=str(alias)))
        finally:
            alias.unlink()
        fp=self.store.seed_family(self.family,self.cp,loader,self.controls)
        collect.assert_called_once_with(input_pin,loader)
        self.assertEqual(self.r.read(fp)['certificate'],self.cp)
        self.assertTrue((self.family/'COLD_READBACK.json').is_file())

    def test_late_copy_drift_sticky_retains_anchors(self):
        import threading
        from unittest.mock import patch
        original=self.store.validate_seed_namespace
        injected=False
        def change_after_family(f,c,m):
            nonlocal injected
            original(f,c,m)
            if not injected and (f/'FAMILY.json').exists():
                path=Path(c[0]['physical']['path'])
                def outsider():
                    path.write_bytes(bytes(b^1 for b in path.read_bytes()))
                thread=threading.Thread(target=outsider)
                thread.start()
                thread.join()
                injected=True
        with patch.object(self.store,'validate_seed_namespace',side_effect=change_after_family):
            with self.assertRaisesRegex(ValueError,'Seed byte readback mismatch'):
                self.materialize()
        self.assertTrue(injected)
        for name in ('INTEGRITY_FAILED.json','COLD_READBACK.json','FAMILY.json'):
            self.assertTrue((self.family/name).is_file())

    def test_seed_mutations_use_bound_directory_descriptors(self):
        from unittest.mock import patch
        import stat
        mkdir, file_open = os.mkdir, os.open
        seen = []
        def check(op, name, fd):
            # Reject an unbound operation before it can make any filesystem change.
            self.assertTrue(fd is not None and fd >= 0 and isinstance(name,str)
                            and name not in ('.','..') and '/' not in name, 'unbound mutation: '+str(name))
            self.assertTrue(stat.S_ISDIR(os.fstat(fd).st_mode))
            seen.append((op,name))
        def checked_mkdir(name, mode=0o777, *, dir_fd=None):
            check('mkdir',name,dir_fd)
            return mkdir(name,mode,dir_fd=dir_fd)
        def checked_file(name, flags, mode=0o777, *, dir_fd=None):
            if flags & os.O_CREAT:
                check('open',name,dir_fd)
                self.assertTrue(flags & os.O_NOFOLLOW and flags & os.O_EXCL)
            return file_open(name,flags,mode,dir_fd=dir_fd)
        source=self.cert['project_sources'][sorted(self.cert['project_sources'])[0]]
        path=Path(source['path'])
        raw=path.read_bytes()
        try:
            path.write_bytes(b'x'*len(raw))
            with patch.object(os,'mkdir',checked_mkdir),patch.object(os,'open',checked_file):
                with self.assertRaises(ValueError): self.materialize()
        finally:
            path.write_bytes(raw)
        self.assertIn(('mkdir','main'),seen)
        self.assertIn(('open',path.name),seen)
        self.assertIn(('open','INTEGRITY_FAILED.json'),seen)

    def test_substituted_family_receives_no_failure_marker(self):
        from unittest.mock import patch
        import threading
        outside=self.family.parents[1]/'outside'
        outside.mkdir()
        sentinel=outside/'sentinel'
        sentinel.write_bytes(b'fixture')
        def retired(f,*unused):
            # Retire the locked reservation inside the fixture and replace its name
            # with the separate sentinel directory. The original fd still identifies it.
            def rotate():
                f.rename(f.with_name('retired'))
                outside.rename(f)
            t=threading.Thread(target=rotate)
            t.start()
            t.join()
            raise ValueError('Retired reservation')
        with patch.object(self.store,'_finish_seed',side_effect=retired):
            with self.assertRaises((ValueError,OSError)): self.materialize()
        self.assertEqual([p.name for p in self.family.iterdir()],[sentinel.name])
        self.assertEqual((self.family/sentinel.name).read_bytes(),b'fixture')

    def _check_source_drift(self, growth):
        from unittest.mock import patch
        from contextlib import contextmanager
        import threading
        owner=sorted(self.cert['project_sources'])[0]
        item=self.cert['project_sources'][owner]
        src=Path(item['path'])
        dst=self.family/'project'/(owner.replace('.','/')+'.lean')
        raw=src.read_bytes()
        real_open=self.store.checked_open
        grew=[]
        @contextmanager
        def source_open(path):
            with real_open(path) as stream:
                if Path(path)!=src or not growth:
                    yield stream
                    return
                class GrowingInput:
                    fileno=stream.fileno
                    def read(self,n):
                        chunk=stream.read(n)
                        if chunk and not grew:
                            def append():
                                with src.open('ab') as f: f.write(b'late')
                                grew.append(True)
                            t=threading.Thread(target=append)
                            t.start()
                            t.join()
                        return chunk
                yield GrowingInput()
        try:
            if not growth: src.write_bytes(raw+b'oversized')
            with patch.object(self.store,'checked_open',source_open):
                with self.assertRaises(ValueError): self.materialize()
        finally:
            src.write_bytes(raw)
        if growth: self.assertEqual(grew,[True])
        self.assertTrue((self.family/'INTEGRITY_FAILED.json').is_file())
        self.assertFalse((self.family/'FAMILY.json').exists())
        self.assertFalse((self.family/'COLD_READBACK.json').exists())
        self.assertLessEqual(dst.stat().st_size if dst.exists() else 0,item['bytes'])

    def test_copy_charged_bound_at_open(self):
        self._check_source_drift(False)

    def test_copy_charged_bound_on_growth(self):
        self._check_source_drift(True)

    def _first_directory_state(self, *, family, sentinel, mode):
        from contextlib import ExitStack
        from unittest.mock import patch
        import fcntl
        # Model exactly the first-open observation. mkdir publishes a real
        # pre-populated fixture directory at the requested component. No timing,
        # symlink, privilege, or writable provider is needed for this regression.
        stage=self.family.parents[1]/'fixture-first-open'
        stage.mkdir(mode=0o700)
        if sentinel:
            (stage/'sentinel').write_bytes(b'original sentinel bytes')
        stage.chmod(mode)
        expected=stage.stat()
        target=self.family if family else self.family/'project'
        mkdir=os.mkdir
        observed=[]
        def provide_state(name, mode=0o777, *, dir_fd=None):
            if name!=target.name:
                return mkdir(name,mode,dir_fd=dir_fd)
            self.assertTrue(os.path.samestat(os.fstat(dir_fd),target.parent.stat()))
            stage.rename(target)
            observed.append(target)
        with ExitStack() as close:
            writer=self.store._SeedWriter(close,self.family)
            if not family:
                writer.reserve()
            with patch.object(os,'mkdir',provide_state):
                with self.assertRaises(ValueError):
                    if family: writer.reserve()
                    else: writer.directory(target)
            self.assertEqual(observed,[target])
            self.assertNotIn(target,writer.dirs)
            self.assertTrue(os.path.samestat(target.stat(),expected))
            self.assertEqual(sorted(p.name for p in target.iterdir()),['sentinel'] if sentinel else [])
            if sentinel:
                self.assertEqual((target/'sentinel').read_bytes(),b'original sentinel bytes')
            if family:
                fd=os.open(target,os.O_DIRECTORY|os.O_RDONLY|os.O_NOFOLLOW)
                try: fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
                finally: os.close(fd)

    def test_first_open_nonempty_family_rejected(self):
        self._first_directory_state(family=True,sentinel=True,mode=0o700)

    def test_first_open_nonempty_descendant_rejected(self):
        self._first_directory_state(family=False,sentinel=True,mode=0o700)

    def test_first_open_wrong_mode_empty_directory_rejected(self):
        self._first_directory_state(family=True,sentinel=False,mode=0o755)


class EpochCase(unittest.TestCase):
    def setUp(self):
        import time
        self.assertTrue((ROOT/'generic_engine.py').is_file(), 'generic multi-epoch engine missing')
        from generic_host_fixture import epoch_fixture
        directory = tempfile.TemporaryDirectory(dir=ROOT/'task-evidence/task3')
        self.addCleanup(directory.cleanup)
        self.e, self.f, self.family, self.foreign = epoch_fixture(Path(directory.name))
        self.parent = self.f['base_context']
        self.calls = []
        self.started = time.monotonic()
        self.f['_invocation_deadline'] = self.started + 3569
        self.limit = None
        self.stopped = None
        self.exit_code = 0
        self.after = None

    def freeze(self, count=1, name='first'):
        self.bp = self.e.freeze_epoch(self.family, self.f, self.parent, name, count)
        self.b = dict(self.e.Reader().read(self.bp), _anchor=self.bp)
        self.stage = Path(self.bp['path']).parent
        return self.b['owners']

    def execute(self, mode, owner, argv, cwd, env, log, timeout, rss):
        from generic_host_fixture import audit_text
        self.calls.append((owner, mode))
        self.assertEqual(self.e.actual_env(self.stage, self.f), env)
        self.assertEqual((timeout, rss), (2400, 12*1024**3))
        if mode == 'full-owned':
            text = audit_text(owner, [*self.f['base_catalog'], *self.b['accepted_before'],
                                      *self.b['owners'][:self.b['owners'].index(owner)+1]],self.f['external_modules'])
        elif mode == 'normal':
            text = 'depends on axioms: [propext]'
        else:
            text = 'replaying '+owner
        with self.e._process_output(log) as out:
            out.write(text.encode())
        if mode == 'normal':
            with self.e._process_output(log.parent/'normal.olean') as out:
                out.write(owner.encode())
        if self.after:
            self.after(log)
        if len(self.calls) == self.limit:
            self.f['_invocation_deadline'] = 0
        return dict(exit_code=self.exit_code, seconds=0.1, stop_reason=self.stopped, sampled_peak_tree_rss_bytes=73)

    def run_epoch(self):
        return self.e.run_batch(self.stage, self.f, self.b, self.execute)

    def resume(self):
        import time
        self.f['_invocation_deadline'] = time.monotonic()+3569
        return self.run_epoch()

    def defer(self, after):
        self.limit = after
        if not after:
            self.f['_invocation_deadline'] = 0
        with self.assertRaises(self.e.BudgetDeferred):
            self.run_epoch()
        self.assertEqual(len(self.calls), after)
        self.assertEqual(len(list(self.stage.glob('steps/*/*/*/COMMAND.json'))), after)

    def attempt(self, index=0):
        owner, mode = self.calls[index]
        return next((self.stage/'steps'/owner/mode).iterdir())

    def ctx(self, owner):
        return self.e.pin_file(self.stage/'accepted-contexts'/(owner+'.json'))

    def assertBlocked(self):
        before = list(self.calls)
        with self.assertRaises((ValueError, OSError, RuntimeError, KeyError)):
            self.resume()
        self.assertEqual(before, self.calls)
        self.assertFalse((self.stage/'state/BATCH_ACCEPTED.json').exists())


class EpochTests(EpochCase):
    def test_first8_next8_tail6_no_padding(self):
        order = self.e.Reader().read(self.f['graph'])['topological_order']
        remaining = [n for n in order if n not in self.f['base_catalog']]
        for name, offset, size in [('one',0,8), ('two',8,8), ('tail',16,6)]:
            if size == 6:
                with self.assertRaises(ValueError):
                    self.freeze(8,'padded')
            owners = self.freeze(size,name)
            self.assertEqual(owners, remaining[offset:offset+size])
            seal = self.run_epoch()
            for i,owner in enumerate(owners):
                context = self.e.Reader().read(self.ctx(owner))
                self.assertEqual(context['batch_seal'], seal)
                self.assertEqual(context['accepted_since_family_base'], remaining[:offset+i+1])
                self.assertEqual(context['successor_authority'], i==size-1)
            self.parent = self.ctx(owners[-1])
            tip = self.e.validate_epoch_parent(self.family,self.f,self.parent)
            self.assertEqual(tip['accepted_since_family_base'],remaining[:offset+size])
            self.assertEqual(len(tip['all_mode_barriers']),len(self.f['base_catalog'])+offset+size)
        self.assertEqual(self.calls,[(n,m) for n in remaining for m in MODES])

    def test_count1_through8_bool0_9_rejected(self):
        order = self.e.Reader().read(self.f['graph'])['topological_order']
        for i in range(1,9):
            self.assertEqual(len(self.e.next_owners(order,self.f['base_catalog'],i)),i)
        for value in [False,True,0,9,-1,1.0]:
            with self.subTest(value=value), self.assertRaises(ValueError):
                self.freeze(value)
        self.assertEqual(list((self.family/'batches').iterdir()),[])

    def test_latest_tip_rollback_intermediate_unsealed_unknown_epoch(self):
        owners = self.freeze(2)
        with self.assertRaises(ValueError):
            self.e.freeze_epoch(self.family,self.f,self.parent,'overlap',1)
        self.run_epoch()
        for p in [self.parent,self.ctx(owners[0])]:
            with self.assertRaises(ValueError):
                self.e.freeze_epoch(self.family,self.f,p,'rollback',1)
        self.parent = self.ctx(owners[1])
        (self.family/'batches'/'unknown').mkdir()
        with self.assertRaises((OSError,ValueError)):
            self.freeze(1,'after')

    def assert_namespace_sticks(self,operation,restore):
        marker=self.family/'INTEGRITY_FAILED.json'
        before=list(self.calls)
        with self.assertRaises((ValueError,OSError)):
            operation()
        self.assertTrue(marker.is_file())
        observed=self.e.pin_file(marker)
        restore()
        with self.assertRaisesRegex(ValueError,'Sticky'):
            operation()
        self.assertEqual(self.e.pin_file(marker),observed)
        self.assertEqual(self.calls,before)

    def test_freeze_unknown_occupied_file_stays_failed_after_removal(self):
        foreign=self.family/'batches/first'
        foreign.write_text('unregistered')
        self.assert_namespace_sticks(self.freeze,foreign.unlink)

    def test_sealed_run_unknown_empty_sibling_stays_failed_after_removal(self):
        self.freeze()
        self.run_epoch()
        foreign=self.family/'batches/foreign'
        foreign.mkdir()
        self.assert_namespace_sticks(self.resume,foreign.rmdir)

    def test_sealed_run_mixed_newer_and_foreign_siblings_sticky(self):
        owner,=self.freeze()
        self.run_epoch()
        oldstage,oldbatch=self.stage,self.b
        self.parent=self.ctx(owner)
        self.freeze(1,'second')
        foreign=self.family/'batches/foreign'
        foreign.mkdir()
        self.assert_namespace_sticks(lambda: self.e.run_batch(oldstage,self.f,oldbatch,self.execute),foreign.rmdir)

    def test_freeze_malformed_newer_batch_sticky_after_restoration(self):
        self.freeze()
        p=Path(self.bp['path'])
        raw=p.read_bytes()
        changed=dict(self.b,owners=['ImbalancedChen.Wrong'])
        del changed['_anchor']
        p.write_bytes(self.e._raw(changed))
        self.assert_namespace_sticks(lambda: self.freeze(1,'next'),lambda: p.write_bytes(raw))

    def test_sealed_run_missing_anchored_epoch_sticky_after_restoration(self):
        owner,=self.freeze()
        self.run_epoch()
        first=self.stage
        self.parent=self.ctx(owner)
        self.freeze(1,'second')
        self.run_epoch()
        outside=self.family.parents[1]/'held-first'
        first.rename(outside)
        self.assert_namespace_sticks(self.resume,lambda: outside.rename(first))

    def test_genuine_newer_chain_and_occupied_name_remain_nonsticky(self):
        owner,=self.freeze()
        self.run_epoch()
        self.parent=self.ctx(owner)
        oldstage,oldbatch=self.stage,self.b
        owner,=self.freeze(1,'second')
        self.run_epoch()
        self.parent=self.ctx(owner)
        self.freeze(1,'third')
        with self.assertRaises(ValueError):
            self.e.run_batch(oldstage,self.f,oldbatch,self.execute)
        with self.assertRaises(ValueError):
            self.e.freeze_epoch(self.family,self.f,self.f['base_context'],'third',1)
        self.assertFalse((self.family/'INTEGRITY_FAILED.json').exists())
        self.assertEqual(len(self.calls),6)

    def test_stale_freeze_preserves_recoverable_sealed_context_gap(self):
        owner,=self.freeze()
        self.run_epoch()
        context=Path(self.ctx(owner)['path'])
        raw=context.read_bytes()
        context.unlink()
        with self.assertRaises(ValueError):
            self.e.freeze_epoch(self.family,self.f,self.parent,'overlap',1)
        self.assertFalse((self.family/'INTEGRITY_FAILED.json').exists())
        self.assertFalse(context.exists())
        self.resume()
        self.assertEqual(context.read_bytes(),raw)
        self.assertEqual(len(self.calls),3)

    def test_membership_all3_and_crossroot_success_unknown_block(self):
        owner, = self.freeze()
        for member in self.f['base_catalog']:
            for mode in MODES:
                with self.assertRaises(ValueError):
                    self.e.authorize_mode(self.f,self.b,member,mode)
        for mode in MODES:
            attempt = self.foreign/'steps'/owner/mode/'1-12345678'
            attempt.mkdir(parents=True)
            (attempt/'COMMAND.json').write_text('{}')
            for filename in [None,'PENDING.json']:
                if filename:
                    (attempt/filename).write_text('{}')
                with self.assertRaises(ValueError):
                    self.e.authorize_mode(self.f,self.b,owner,mode)
            import shutil
            shutil.rmtree(attempt.parent)
        self.assertEqual(self.calls,[])

    def test_shared_freshalias_body_type_axiom_importscope(self):
        from generic_host_fixture import audit_text
        owner, = self.freeze()
        helper = self.e.Reader().raw(self.b['helpers'][0]).decode()
        self.assertIn('addDeclCore 0 0 declaration',helper)
        self.assertIn('original with name := aliasName',helper)
        project = [*self.f['base_catalog'],owner]
        for n in project:
            self.assertIn('import '+n+'\n',helper)
        text = audit_text(owner,project)
        parsed = self.e.parse_owned(text,owner,project,['Lean'])
        self.assertEqual(parsed['shared'][owner][0]['type'],'∀ n : Nat, n = n')
        self.assertFalse(parsed['shared'][owner][0]['identical_body'])
        for old,new in [('"proof_body_kernel_checked": true','"proof_body_kernel_checked": false'),
                        ('"propext"','"sorryAx"'),('∀ n : Nat, n = n','⋯'),('"Lean"','"Foreign"')]:
            with self.subTest(old=old),self.assertRaises(ValueError):
                self.e.parse_owned(text.replace(old,new),owner,project,['Lean'])

    def test_canonical_restore_before_later_D(self):
        owner, = self.freeze()
        self.run_epoch()
        self.parent = self.ctx(owner)
        selected = self.e.Reader().read(self.parent)['project_closure'][owner]
        canonical = Path(selected['selected_object']['path'])
        self.freeze(1,'next')
        canonical.unlink()
        self.run_epoch()
        self.assertEqual(self.e.pin_file(canonical),selected['selected_object'])
        self.assertFalse(canonical.samefile(selected['normal_success_artifact']['path']))

    def test_closed_engine_alias_before_load(self):
        from generic_source_loader import SourceLoader,LEGACY
        pins = {name:pin(name) for name in LEGACY}
        with self.assertRaises(ValueError):
            SourceLoader({**pins,'generic_engine':pins['shape_engine']})
        loader = SourceLoader({**pins,'generic_engine':self.e.pin_file(ROOT/'generic_engine.py')})
        self.assertEqual(loader.executed,[])
        for name in LEGACY:
            with self.assertRaises(ValueError):
                loader.load(name)
        self.assertEqual(loader.executed,[])

    def test_existing_family_identity_and_private_binding_before_write(self):
        self.f['family_root'] = str(self.foreign)
        with self.assertRaises(ValueError):
            self.freeze()
        self.assertEqual(list((self.family/'batches').iterdir()),[])
        self.f['family_root'] = str(self.family)
        (self.family/'batches').chmod(0o755)
        with self.assertRaises(ValueError):
            self.freeze()
        self.assertEqual(list((self.family/'batches').iterdir()),[])


    def test_crossmode_unknown_prevents_first_command(self):
        owner,=self.freeze()
        attempt=self.foreign/'steps'/owner/'full-owned'/'22-12345678'
        attempt.mkdir(parents=True)
        (attempt/'COMMAND.json').write_text('{}')
        self.assertBlocked()

    def test_public_authorization_requires_successful_serial_prefix(self):
        owner,=self.freeze()
        with self.assertRaises(ValueError):
            self.e.authorize_mode(self.f,self.b,owner,'stock-leanchecker')
        self.defer(1)
        self.e.authorize_mode(self.f,self.b,owner,'stock-leanchecker')
        (self.attempt()/'PROCESS_RETURN.json').unlink()
        with self.assertRaises((ValueError,RuntimeError)):
            self.e.authorize_mode(self.f,self.b,owner,'stock-leanchecker')

    def test_run_old_sealed_epoch_cannot_poison_successor(self):
        owner,=self.freeze()
        self.run_epoch()
        previous=self.stage,self.b
        self.parent=self.ctx(owner)
        self.freeze(1,'second')
        stage,batch=self.stage,self.b
        self.stage,self.b=previous
        with self.assertRaises(ValueError):
            self.resume()
        self.stage,self.b=stage,batch
        self.resume()
        self.assertEqual(len(self.calls),6)

    def test_fullwidth_seed_three_real_byte_boundaries(self):
        import time
        from collections import Counter
        from unittest.mock import patch
        from generic_host_fixture import epoch_fixture
        scratch=tempfile.TemporaryDirectory(dir=ROOT/'task-evidence/task3')
        self.addCleanup(scratch.cleanup)
        self.e,self.f,self.family,self.foreign=epoch_fixture(Path(scratch.name),wide=True)
        self.parent=self.f['base_context']
        self.f['_invocation_deadline']=time.monotonic()+3500
        owners=self.freeze()
        self.assertEqual(len(self.f['all_mode_barriers']),1643)
        self.assertEqual(len(self.e.Reader().read(self.f['graph'])['entries']),334)
        for member in self.f['base_catalog']:
            for mode in MODES:
                with self.assertRaises(ValueError):
                    self.e._authorize(self.f,self.b,{'project_closure':self.f['base_catalog']},member,mode)
        selector=self.e.Reader().read(self.b['global_inputs'])
        expected=self.e.unique([*self.e.Reader().read(selector['baseline']),*selector['prefix_inputs'],
                                *selector['batch_static'],self.f['_anchor'],self.b['_anchor'],selector['baseline'],self.b['global_inputs']])
        counts=Counter()
        raw=self.e.c._actual_seed_pin
        def observe(stream,path,*args,**kwargs):
            item=raw(stream,path,*args,**kwargs)
            if str(path) in domain:
                counts[str(path)]+=1
            return item
        domain={p['path'] for p in expected}
        cert=self.e.Reader().read(self.f['certificate'])
        for key in ('original_physical_G','b1_physical_G','qualified_files','raw_inputs'):
            self.assertTrue({p['path'] for p in cert[key]}<=domain)
        with patch.object(self.e.c,'_actual_seed_pin',observe):
            self.defer(0)
            seal=self.resume()
        self.assertTrue(all(counts[path]==3 for path in domain))
        self.assertEqual(self.calls,[(owners[0],m) for m in MODES])
        print('synthetic full-width base 1643; G',self.e.map_summary(expected),'boundaries PRE/RESUME/POST; seal',
              self.e.Reader().read(seal)['status'],flush=True)


class RecoveryTests(EpochCase):
    def test_normal_once_stock_defer_resume(self):
        owner, = self.freeze()
        self.defer(1)
        self.resume()
        self.assertEqual(self.calls,[(owner,m) for m in MODES])
        self.assertEqual(len(list((self.stage/'state').glob('RESUME-*'))),1)

    def test_b8_mid_owner_and_next_owner(self):
        owners = self.freeze(8)
        self.defer(4)
        self.limit = 6
        with self.assertRaises(self.e.BudgetDeferred):
            self.resume()
        self.assertFalse((self.stage/'steps'/owners[2]).exists())
        self.resume()
        self.assertEqual(self.calls,[(n,m) for n in owners for m in MODES])

    def test_return_without_result_and_pending_missing(self):
        from unittest.mock import patch
        class PowerLoss(BaseException): pass
        self.freeze()
        put=self.e._put
        def crash_after_return(writer,path,value):
            pin=put(writer,path,value)
            if path.name=='PROCESS_RETURN.json':
                raise PowerLoss()
            return pin
        with patch.object(self.e,'_put',crash_after_return),self.assertRaises(PowerLoss):
            self.run_epoch()
        attempt=self.attempt()
        self.assertTrue((attempt/'PROCESS_RETURN.json').is_file())
        self.assertFalse((attempt/'RESULT.json').exists())
        self.assertFalse((attempt/'PENDING.json').exists())
        self.assertFalse(list((self.stage/'state').glob('DEFER-*.json')))
        self.resume()
        result=self.e.Reader().read(self.e.pin_file(attempt/'RESULT.json'))
        self.assertEqual(result['recovery_local_post']['scope'],'actual_recovery_time')
        self.assertGreater(result['recovery_local_post']['observed_unix_ns'],0)
        self.assertEqual(len(self.calls),3)

    def test_defer_pinned_result_and_pending_cannot_be_replaced(self):
        self.freeze()
        self.defer(1)
        attempt=self.attempt()
        mark,=self.stage.glob('state/DEFER-*.json')
        pin=self.e.pin_file(mark)
        for name in ('PENDING.json','RESULT.json'):
            (attempt/name).unlink()
        self.assertBlocked()
        self.assertEqual(len(self.calls),1)
        self.assertEqual(self.e.pin_file(mark),pin)
        self.assertTrue((self.family/'INTEGRITY_FAILED.json').is_file())

    def test_pending_canonical_and_context_missing(self):
        owner, = self.freeze()
        self.defer(1)
        (self.attempt()/'PENDING.json').unlink()
        canonical = self.e.module_path(self.family,'objects',owner,'.olean')
        canonical.unlink()
        seal=self.resume()
        context=self.ctx(owner)
        Path(context['path']).unlink()
        self.assertEqual(self.resume(),seal)
        self.assertEqual(self.ctx(owner),context)
        self.assertEqual(canonical.read_bytes(),owner.encode())
        self.assertEqual(len(self.calls),3)

    def test_all24_complete_missing_post_zero_executor(self):
        from unittest.mock import patch
        class PowerLoss(BaseException): pass
        self.freeze(8)
        real=self.e._snapshot
        def interrupt(*args,**kw):
            if args[2]=='POST':
                raise PowerLoss()
            return real(*args,**kw)
        with patch.object(self.e,'_snapshot',interrupt),self.assertRaises(PowerLoss):
            self.run_epoch()
        self.assertEqual(len(self.calls),24)
        self.assertFalse(list((self.stage/'state').glob('POST-*')))
        self.resume()
        self.assertEqual(len(self.calls),24)
        self.assertEqual(len(list((self.stage/'state').glob('POST-*'))),1)

    def test_command_only_no_retry(self):
        self.freeze()
        self.defer(1)
        for name in ['PENDING.json','RESULT.json','PROCESS_RETURN.json']:
            (self.attempt()/name).unlink()
        self.assertBlocked()

    def failed(self, exit_code, reason):
        self.freeze()
        self.exit_code,self.stopped=exit_code,reason
        with self.assertRaises((ValueError,RuntimeError)):
            self.run_epoch()
        self.assertTrue((self.attempt()/'RESULT.json').is_file())
        self.assertFalse((self.attempt()/'PENDING.json').exists())
        self.assertBlocked()

    def test_failed_no_retry(self): self.failed(1,None)
    def test_stopped_no_retry(self): self.failed(-9,'wall_timeout')

    def e1(self,value):
        import json
        self.freeze()
        self.defer(1)
        attempt=self.attempt()
        (attempt/'PENDING.json').unlink()
        path=attempt/'RESULT.json'
        result=json.loads(path.read_bytes())
        if value is None:
            del result['mode_validation_error']
        else:
            result['mode_validation_error']=value
        path.write_text(json.dumps(result))
        self.assertBlocked()
        self.assertFalse((attempt/'PENDING.json').exists())

    def test_e1_missing(self): self.e1(None)
    def test_e1_empty(self): self.e1('')
    def test_e1_nonempty(self): self.e1('prior validation error')

    def test_e2_emptyhistory_real_resume_and_pre_immutable(self):
        self.freeze()
        self.defer(0)
        pre=self.e.pin_file(self.stage/'state/GLOBAL_PRE.json')
        self.resume()
        self.assertEqual(self.e.pin_file(self.stage/'state/GLOBAL_PRE.json'),pre)
        resume,=(self.stage/'state').glob('RESUME-*')
        report=self.e.Reader().read(self.e.pin_file(resume))
        self.assertGreater(report['bytes_read'],0)
        self.assertTrue(report['matched'])

    def test_e2_g_only_corruption_sticky_after_restore(self):
        self.freeze()
        self.defer(0)
        target=self.foreign/'old-physical-G'
        raw=target.read_bytes()
        target.write_bytes(raw+b'!')
        self.assertBlocked()
        target.write_bytes(raw)
        self.assertBlocked()
        self.assertTrue((self.family/'INTEGRITY_FAILED.json').is_file())

    def e3(self, kind):
        self.freeze()
        path=self.stage/'tmp'/'unknown'
        if kind=='file': path.touch()
        if kind=='directory': path.mkdir()
        if kind=='link': path.symlink_to(self.foreign,target_is_directory=True)
        self.assertBlocked()
        self.assertEqual(self.calls,[])

    def test_e3_unknown_file(self): self.e3('file')
    def test_e3_empty_directory(self): self.e3('directory')
    def test_e3_directory_link(self): self.e3('link')

    def test_e3_post_executor_records_real_call_zero_seal(self):
        import threading
        self.freeze()
        path=self.stage/'tmp/unexpected-after-process'
        def inject(log):
            thread=threading.Thread(target=path.touch)
            thread.start()
            thread.join()
        self.after=inject
        with self.assertRaises(ValueError):
            self.run_epoch()
        self.assertEqual(len(self.calls),1)
        self.assertTrue(path.is_file())
        self.assertTrue((self.attempt()/'PROCESS_RETURN.json').is_file())
        self.assertFalse((self.stage/'state/BATCH_ACCEPTED.json').exists())

    def test_stale_post_cannot_cover_later_processes(self):
        self.freeze()
        self.defer(1)
        pre,=self.stage.glob('state/PRE-*.json')
        r=self.e.Reader().read(self.e.pin_file(pre))
        r['purpose']='POST'
        (pre.parent/pre.name.replace('PRE-','POST-')).write_bytes(self.e._raw(r))
        self.assertBlocked()

    def test_corrupt_canonical_is_preserved_and_sticky(self):
        owner,=self.freeze()
        self.defer(1)
        canonical=self.e.module_path(self.family,'objects',owner,'.olean')
        original=canonical.read_bytes()
        canonical.write_bytes(b'mismatched selected object')
        self.assertBlocked()
        self.assertEqual(canonical.read_bytes(),b'mismatched selected object')
        canonical.write_bytes(original)
        self.assertBlocked()

    def test_sealed_context_recovery_rechecks_physical_G(self):
        owner,=self.freeze()
        self.run_epoch()
        context=Path(self.ctx(owner)['path'])
        context.unlink()
        (self.foreign/'old-physical-G').write_bytes(b'altered since successful POST')
        with self.assertRaises(ValueError):
            self.resume()
        self.assertFalse(context.exists())
        self.assertTrue((self.family/'INTEGRITY_FAILED.json').is_file())
        self.assertEqual(len(self.calls),3)

    def test_freeze_sticky_on_anchored_ancestor_D_mismatch(self):
        owner,=self.freeze()
        self.run_epoch()
        self.parent=self.ctx(owner)
        log=self.attempt()/'output.log'
        raw=log.read_bytes()
        log.write_bytes(raw+b'!')
        with self.assertRaises(ValueError):
            self.freeze(1,'next')
        log.write_bytes(raw)
        with self.assertRaises(ValueError):
            self.freeze(1,'next')
        self.assertFalse((self.family/'batches/next').exists())

    def test_nonprefix_attempt_never_promoted(self):
        owner,=self.freeze()
        self.defer(1)
        mode=self.attempt().parent
        mode.rename(mode.with_name('full-owned'))
        self.assertBlocked()

    def test_bound_executor_denies_external_writes_and_spawn(self):
        import subprocess
        self.freeze()
        def try_external(log):
            fd=os.open(self.foreign,os.O_RDONLY|os.O_DIRECTORY)
            try:
                with self.assertRaises(ValueError): os.open('escape',os.O_CREAT|os.O_WRONLY,dir_fd=fd)
                with self.assertRaises(ValueError): os.mkdir('escape',dir_fd=fd)
                with self.assertRaises(ValueError): (self.foreign/'escape').touch()
                with self.assertRaises(ValueError): subprocess.Popen(['/nonexistent-task3-forbidden-executable'])
            finally: os.close(fd)
        self.after=try_external
        self.run_epoch()
        self.assertFalse((self.foreign/'escape').exists())


class Task3Round1Tests(EpochCase):
    def fixture_links(self,root):
        from hashlib import sha256
        root.mkdir()
        rows=[]
        policy={}
        expected={}
        for name in ('libc++abi.so','libunwind.so'):
            raw=(name+' synthetic bytes').encode()
            sha=sha256(raw).hexdigest()
            middle,final=name+'.1',name+'.1.0'
            (root/final).write_bytes(raw)
            (root/middle).symlink_to(final)
            (root/name).symlink_to(middle)
            for leaf,chain in [(name,(middle,final)),(middle,(final,))]:
                policy[leaf]=(chain,len(raw),sha)
                rows.append(dict(path=str(root/leaf),bytes=len(raw),sha256=sha))
            rows.append(self.e.pin_file(root/final))
            expected[final]=raw
        return policy,rows

    def test_runtime_aliases_cold_pre_resume_post_sealed_are_distinct_reads(self):
        import time
        from collections import Counter
        from unittest.mock import patch
        from generic_host_fixture import _epoch_install,seed_fixture
        root=Path(tempfile.mkdtemp(dir=ROOT/'task-evidence/task3'))
        self.addCleanup(__import__('shutil').rmtree,root)
        self.e,install,controls=_epoch_install(root)
        store=self.e.c
        cert,cp,more=seed_fixture(root/'wide')
        lib=root/'lib'
        policy,rows=self.fixture_links(lib)
        cert['original_physical_G']+=rows
        cert['original_global_expected']=store.map_summary(cert['original_physical_G'])
        import generic_parent as p
        cert['parent_global_expected']=store.map_summary(i for k in p.G_DOMAINS for i in cert[k])
        Path(cp['path']).write_bytes(self.e._raw(cert))
        cp=store.pin_file(Path(cp['path']))
        counts=Counter()
        original=store._actual_seed_pin
        names={r['path'] for r in rows}
        def count(stream,path,*args,**kw):
            actual=original(stream,path,*args,**kw)
            if str(path) in names: counts[str(path)]+=1
            return actual
        with patch.object(store,'_RUNTIME_LIB',lib,create=True),patch.object(store,'_RUNTIME_LINKS',policy,create=True),patch.object(store,'_actual_seed_pin',count):
            self.family=install/'families/main'
            fp=store._seed_verified(self.family,cp,cert,[*controls,*more])
            self.assertEqual(counts,dict.fromkeys(names,1))
            self.f=dict(store.Reader().read(fp),_anchor=fp,_invocation_deadline=time.monotonic()+3500)
            self.parent=self.f['base_context']
            owner,=self.freeze()
            self.defer(0)
            self.assertEqual(counts,dict.fromkeys(names,2))
            seal=self.resume()
            self.assertEqual(counts,dict.fromkeys(names,4))
            Path(self.ctx(owner)['path']).unlink()
            self.assertEqual(self.resume(),seal)
            self.assertEqual(counts,dict.fromkeys(names,5))
            self.assertEqual(len(self.calls),3)
            print('Six distinct synthetic runtime rows each streamed in cold/PRE/RESUME/POST/sealed recovery.',flush=True)

    def test_runtime_policy_matches_audited_metadata_and_rejects_link_changes(self):
        from unittest.mock import patch
        import hashlib,json
        c=self.e.c
        audit=Path('/workspace/p26-original-runtime-link-metadata-audit-20261128/READBACK.json')
        raw=audit.read_bytes()
        self.assertEqual(hashlib.sha256(raw).hexdigest(),'9460dd9250ce27eccb554cd2f6d14702044e68eb9511ebe4282b2dd1b4d27dcf')
        expected={}
        for row in json.loads(raw)['runtime_file_links']:
            logical=row['logical_pin']
            path=Path(logical['path'])
            chain=tuple(v['target_text'] for v in row['link_chain'])
            self.assertEqual(path.parent,c._RUNTIME_LIB)
            self.assertEqual([v['path'] for v in row['link_chain']],[str(path),*[str(path.parent/n) for n in chain[:-1]]])
            self.assertEqual(row['regular_target_pin'],dict(logical,path=str(path.parent/chain[-1])))
            expected[path.name]=(chain,logical['bytes'],logical['sha256'])
        self.assertEqual(c._RUNTIME_LINKS,expected)
        self.assertEqual(len(expected),12)
        lib=self.foreign/'lib'
        policy,rows=self.fixture_links(lib)
        leaf=lib/'libunwind.so'
        logical=next(i for i in rows if i['path']==str(leaf))
        target=lib/'libunwind.so.1.0'
        with patch.object(c,'_RUNTIME_LIB',lib),patch.object(c,'_RUNTIME_LINKS',policy):
            self.assertEqual(c._checked_G_pin(logical),logical)
            with self.assertRaises(OSError):
                c.Reader().check(logical)
            for alt in [lib/'extra',self.family/'unregistered.so']:
                alt.symlink_to(target)
                with self.assertRaises((OSError,ValueError)):
                    c._checked_G_pin(dict(logical,path=str(alt)))
            for replacement in ['libunwind.so.1.0','unknown',str(target),'.','../outside']:
                leaf.unlink()
                leaf.symlink_to(replacement)
                with self.subTest(replacement=replacement),self.assertRaises((OSError,ValueError)):
                    c._checked_G_pin(logical)
            leaf.unlink()
            leaf.symlink_to('libunwind.so.1')
            raw=target.read_bytes()
            target.unlink()
            for kind in ('dangling','extra-hop','directory','changed bytes'):
                if kind=='extra-hop': target.symlink_to('extra')
                if kind=='directory': target.mkdir()
                if kind=='changed bytes': target.write_bytes(raw+b'!')
                with self.subTest(kind=kind),self.assertRaises((OSError,ValueError)):
                    c._checked_G_pin(logical)
                if target.is_symlink(): target.unlink()
                elif target.is_dir(): target.rmdir()
            target.write_bytes(raw)
            with self.assertRaises(ValueError):
                c._checked_G_pin(dict(logical,bytes=logical['bytes']+1))
            keep=lib.with_name('real-lib')
            lib.rename(keep)
            lib.symlink_to(keep,target_is_directory=True)
            with self.assertRaises((OSError,ValueError)):
                c._checked_G_pin(logical)

    def false_post(self):
        pre,=self.stage.glob('state/PRE-*.json')
        r=self.e.Reader().read(self.e.pin_file(pre))
        r['purpose']='POST'
        p=pre.with_name(pre.name.replace('PRE-','POST-'))
        p.write_bytes(self.e._raw(r))
        return p

    def test_post_injected_during_last_process_has_return_but_no_seal(self):
        import threading
        self.freeze()
        def inject(log):
            if len(self.calls)==3:
                t=threading.Thread(target=self.false_post)
                t.start()
                t.join()
        self.after=inject
        with self.assertRaises(ValueError):
            self.run_epoch()
        self.assertEqual(len(self.calls),3)
        self.assertTrue((self.attempt(2)/'PROCESS_RETURN.json').is_file())
        self.assertTrue((self.family/'INTEGRITY_FAILED.json').is_file())
        self.assertFalse((self.stage/'state/BATCH_ACCEPTED.json').exists())
        self.assertFalse(list((self.stage/'accepted-contexts').iterdir()))

    def test_twentyfour_completed_foreign_post_between_jobs(self):
        from unittest.mock import patch
        class PowerLoss(BaseException): pass
        self.freeze(8)
        orig=self.e._snapshot
        def stop(s,w,purpose):
            if purpose=='POST': raise PowerLoss()
            return orig(s,w,purpose)
        with patch.object(self.e,'_snapshot',stop),self.assertRaises(PowerLoss):
            self.run_epoch()
        self.assertEqual(len(self.calls),24)
        self.false_post()
        self.assertBlocked()
        self.assertTrue((self.family/'INTEGRITY_FAILED.json').is_file())

    def test_genuine_post_crash_preserves_ordered_history_on_recovery(self):
        from unittest.mock import patch
        class PowerLoss(BaseException): pass
        owners=self.freeze(2)
        put=self.e._put
        def stop(w,path,value):
            if path.name=='BATCH_ACCEPTED.json': raise PowerLoss()
            return put(w,path,value)
        with patch.object(self.e,'_put',stop),self.assertRaises(PowerLoss):
            self.run_epoch()
        post,=self.stage.glob('state/POST-*.json')
        post_pin=self.e.pin_file(post)
        seal=self.e.Reader().read(self.resume())
        self.assertEqual(seal['global_post'],post_pin)
        report=self.e.Reader().read(post_pin)
        intent=self.e.Reader().read(report['post_intent'])
        self.assertEqual(intent['pending_mode_receipts'],seal['pending_mode_receipts'])
        self.assertEqual(intent['global_pre'],seal['global_pre'])
        self.assertEqual(self.calls,[(n,m) for n in owners for m in MODES])
        self.e.validate_epoch_parent(self.family,self.f,self.ctx(owners[-1]))

    def test_defer_two_lost_stock_rejects_public_authorization(self):
        import shutil
        owner,=self.freeze()
        self.defer(2)
        shutil.rmtree(self.attempt(1).parent)
        with self.assertRaises(ValueError):
            self.e.authorize_mode(self.f,self.b,owner,'stock-leanchecker')
        self.assertEqual(len(self.calls),2)

    def test_defer_two_lost_stock_sticky_zero_reexecution(self):
        import shutil
        self.freeze()
        self.defer(2)
        mark,=self.stage.glob('state/DEFER-*.json')
        saved=self.e.pin_file(mark)
        shutil.rmtree(self.attempt(1).parent)
        self.assertBlocked()
        self.assertTrue((self.family/'INTEGRITY_FAILED.json').is_file())
        self.assertEqual(self.e.pin_file(mark),saved)
        self.assertEqual(len(self.calls),2)

    def test_defer_completed_identities_control(self):
        owner,=self.freeze()
        self.defer(2)
        mark,=self.stage.glob('state/DEFER-*.json')
        value=self.e.Reader().read(self.e.pin_file(mark))
        self.assertEqual(value['pending_mode_receipts'],[self.e.pin_file(self.attempt(i)/'PENDING.json') for i in (0,1)])
        self.e.authorize_mode(self.f,self.b,owner,'full-owned')
        self.resume()
        self.assertEqual(self.calls,[(owner,m) for m in MODES])

    def test_freeze_base_D_sticky_and_caller_errors_harmless(self):
        parent=self.parent
        self.parent=dict(parent,bytes=parent['bytes']+1)
        with self.assertRaises(ValueError): self.freeze()
        self.parent=parent
        with self.assertRaises(ValueError): self.freeze(False)
        self.assertFalse((self.family/'INTEGRITY_FAILED.json').exists())
        path=Path(parent['path'])
        raw=path.read_bytes()
        path.write_bytes(raw+b'!')
        with self.assertRaises(ValueError): self.freeze()
        path.write_bytes(raw)
        with self.assertRaises(ValueError): self.freeze()
        self.assertTrue((self.family/'INTEGRITY_FAILED.json').exists())
        self.assertFalse(list((self.family/'batches').iterdir()))

    def test_freeze_anchored_child_batch_read_sticky(self):
        owner,=self.freeze()
        self.run_epoch()
        self.parent=self.ctx(owner)
        path=Path(self.bp['path'])
        raw=path.read_bytes()
        path.write_bytes(raw+b'!')
        with self.assertRaises(ValueError): self.freeze(1,'next')
        path.write_bytes(raw)
        with self.assertRaises(ValueError): self.freeze(1,'next')
        self.assertTrue((self.family/'INTEGRITY_FAILED.json').exists())
        self.assertEqual(len(self.calls),3)


    def test_sealed_reentry_anchored_ancestor_read_sticky(self):
        owner,=self.freeze()
        older=Path(self.bp['path'])
        self.run_epoch()
        self.parent=self.ctx(owner)
        self.freeze(1,'second')
        self.run_epoch()
        raw=older.read_bytes()
        older.write_bytes(raw+b'!')
        with self.assertRaises(ValueError): self.resume()
        older.write_bytes(raw)
        with self.assertRaises(ValueError): self.resume()
        self.assertTrue((self.family/'INTEGRITY_FAILED.json').is_file())
        self.assertEqual(len(self.calls),6)

if __name__=='__main__': unittest.main(verbosity=2)
