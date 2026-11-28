"""In-memory pin-shaped synthetic records. No provider files or proof processes."""
import hashlib
import json

SHAPE = 'ImbalancedChen.P2OriginalSaving19Geometry06ScalableShapeArrays'
ROWS = 'ImbalancedChen.P2OriginalSaving19Geometry06ScalableRowsNode000To014'
OLD = ['ImbalancedChen.P2OriginalSaving19ArchiveGeometryData06', 'ImbalancedChen.P2OriginalSaving19ArchiveMomentData06']
MODES = ['normal', 'stock-leanchecker', 'full-owned']
PROTOCOL = 'source_revision4_shape_family_batch_global_boundary_v1'

def pin(name, content=None):
    raw = (content or name).encode()
    return dict(path='/synthetic/' + name, bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest())

def record(mode, owner=SHAPE):
    return dict(owner=owner, mode=mode, **{k:pin(owner+'/'+mode+'/'+k) for k in ('marker','command','log','result','process_return','local_inputs')},
                object=pin('permanent', 'olean') if mode=='normal' else None, validated={})

def assemble():
    authority = {k:pin(k) for k in ('b1_family','b1_batch','b1_seal','b1_context')}
    base = {n:{'source':pin(n+'.lean'), 'selected_object':pin(n+'.olean')} for n in [ROWS,*OLD]}
    fam = dict(base_catalog=base, base_context=pin('base'), certificate=pin('cert'),
               project_sources={SHAPE:pin('source')}, runtime={'lean':pin('lean')}, native_artifacts=[pin('native')], lean_path='/synthetic/objects')
    batch = dict(parent_context=fam['base_context'], owners=[SHAPE],family=authority['b1_family'])
    records = [record(m) for m in MODES]
    canonical = pin('canonical','olean')
    seal = dict(protocol=PROTOCOL, status='BATCH_ACCEPTED', family=authority['b1_family'], batch=authority['b1_batch'],
                global_validation_scope='batch_boundary',parent_context=batch['parent_context'],owners=[SHAPE],pending_mode_receipts=[r['marker'] for r in records],formal_acceptance=True,P2_6_complete=False)
    ctx = dict(schema='shape_b1_accepted1643_context_v1', protocol=PROTOCOL, family=authority['b1_family'],
               batch=authority['b1_batch'],batch_seal=authority['b1_seal'],accepted_parent=fam['base_context'],qualified_parent=fam['certificate'],
               project_closure={**base,SHAPE:dict(source=fam['project_sources'][SHAPE],selected_object=canonical,normal_success_artifact=records[0]['object'],origin='new_shape_B1_original_successful_modes')},
               native_artifacts=fam['native_artifacts'],runtime=fam['runtime'],lean_path=fam['lean_path'],accepted_new_modules=[SHAPE],formal_acceptance=True,
               original_full_snapshot_verified=False,Cell06_integral_complete=False,P2_6_complete=False)
    qa = dict(schema='p26_b1_actual_run_independent_acceptance_review_v1',status='ACCEPTED_B1_CONTEXT_1643', counts={'Critical':0,'Important':0,'Minor':0},
              context=authority['b1_context'],seal=authority['b1_seal'],family=authority['b1_family'],batch=authority['b1_batch'],accepted_parent=fam['base_context'],
              formal_acceptance=True,B1_formal_acceptance_verified=True,new_context_usable_as_accepted_parent=True,
              original_full_snapshot_verified=False,Cell06_integral_complete=False,P2_6_complete=False)
    return authority, fam, batch, seal, ctx, records, canonical, qa

def triple_fixture(root,loader,corrupt=None):
    """Create small files with the B1 raw receipt format, including a shared occurrence."""
    from pathlib import Path
    from generic_common import pin_file, unique, map_summary
    root=Path(root)
    family=root/'family'
    stage=family/'batches/shapeArraysB1'

    def put(path,data):
        path.parent.mkdir(parents=True,exist_ok=True)
        raw=data if isinstance(data,bytes) else json.dumps(data,sort_keys=True).encode()
        path.write_bytes(raw)
        return pin_file(path)

    a,f,b,s,ctx,_,_,qa=assemble()
    f.update(family_root=str(family),environment={'sysroot':str(root/'sysroot')},external_modules=['Lean'],
             runtime={k:put(root/'runtime'/k,k.encode()) for k in ('lean','leanchecker')}, code_pins=[],authority_D_anchors=[])
    source=put(family/'project'/Path(SHAPE.replace('.','/')+'.lean'),b'synthetic-source')
    f['project_sources']={SHAPE:source}
    helper=put(stage/'helpers'/(SHAPE+'.Owned.lean'),b'synthetic-helper')
    b['helpers']=[helper]
    env={'HOME':str(stage/'home'),'TMPDIR':str(stage/'tmp'),'LANG':'C.UTF-8','LC_ALL':'C.UTF-8','TZ':'UTC',
         'LEAN_PATH':f['lean_path'],'LEAN_NUM_THREADS':'1','OMP_NUM_THREADS':'1','LEAN_SYSROOT':str(root/'sysroot'),
         'PATH':str(root/'sysroot')+'/bin:/usr/bin:/bin'}
    b['environment_sha256']=hashlib.sha256(json.dumps(env,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    qa.update(Lean_environment=env,Lean_environment_sha256=b['environment_sha256'],modes=[])
    canon=put(family/'objects'/Path(SHAPE.replace('.','/')+'.olean'),b'synthetic-olean')
    s.update(global_pre=pin('pre'),pending_mode_receipts=[])
    common=[source,helper,*f['runtime'].values()]
    allpins=[]
    flags=['--trust=0','-DwarningAsError=true','-j1','-M12288','-DmaxRecDepth=1000000','-DmaxHeartbeats=0']
    typ='∀ n : Nat, n = n'
    decl=dict(module=SHAPE,name=SHAPE+'.test',type=typ,axioms=['propext'],axiom=False,partial=False,unsafe=False)
    shared=dict(decl,name=ROWS+'.other',canonical_module=ROWS,identical_metadata=True,proof_body_kernel_checked=True,identical_body=False)
    inv=dict(module=SHAPE,environment=[decl['name']],shared=[shared['name']],serialized=[shared['name'],decl['name']])
    complete=dict(module=SHAPE,count=1,shared_count=1,serialized_count=2)
    imports=[*f['base_catalog'],SHAPE,'Lean']
    qa['owned_audit']=dict(canonical_count=1,shared_occurrences=1,target_modules=1,inventory=inv,complete=complete,
                          type_total_characters=len(typ),type_max_characters=len(typ),imports=len(imports),project_imports=len(imports)-1,external_imports=1,
                          declaration_type_index=[dict(name=decl['name'],type_characters=len(typ),type_sha256=hashlib.sha256(typ.encode()).hexdigest(),
                                                       axioms=['propext'],axiom=False,partial=False,unsafe=False)])
    for index,mode in enumerate(MODES):
        directory=stage/'steps'/SHAPE/mode/(str(100+index)+'-00000001')
        args=[[f['runtime']['lean']['path'],*flags,'-o','__NORMAL_OUTPUT__',source['path']],
              [f['runtime']['leanchecker']['path'],'--verbose',SHAPE],[f['runtime']['lean']['path'],*flags,helper['path']]][index]
        ident=dict(protocol=PROTOCOL,family=a['b1_family'],batch=a['b1_batch'],key=SHAPE,mode=mode,global_validation_scope='batch_boundary',
                   batch_pre=s['global_pre'],environment_sha256=b['environment_sha256'],argv=args,cwd=str(family/'project'),timeout=2400,rss_bytes=12*1024**3)
        local=unique(common)
        if corrupt=='local' and index==2: local=local[:-1]
        lp=put(directory/'LOCAL_INPUTS.json',local)
        actual=[str(directory/'normal.olean') if arg=='__NORMAL_OUTPUT__' else arg for arg in args]
        command=dict(identity=ident,actual_argv=actual,local_inputs=lp,started_unix_ns=5000+index)
        if corrupt=='argv' and index==1: actual.append('--wrong')
        cp=put(directory/'COMMAND.json',command)
        obj=None
        if index==0:
            obj=put(directory/'normal.olean',b'synthetic-olean')
            text='depends on axioms: [propext]'
        elif index==1:
            text='replaying '+SHAPE
        else:
            text='\n'.join('P26_CELL06_AUDIT_'+key+' '+json.dumps(row) for key,row in
                           [('IMPORTS',imports),('DECL',decl),('SHARED',shared),('INVENTORY',inv),('COMPLETE',complete)])
        log=put(directory/'output.log',text.encode())
        metrics=dict(exit_code=0,stop_reason=None,seconds=0.1,sampled_peak_tree_rss_bytes=10)
        ret=put(directory/'PROCESS_RETURN.json',dict(protocol=PROTOCOL,identity=ident,command=cp,log=log,object=obj,process_result=metrics,
                status='PROCESS_RETURNED_PENDING_LOCAL_AND_GLOBAL_CHECKS',formal_acceptance=False))
        result=dict(**metrics,protocol=PROTOCOL,command=cp,process_return=ret,log=log,object=obj,mode_validation_error=None,formal_acceptance=False,
                    global_validation_scope='batch_boundary',timings={},local_post=dict(inputs=lp,all_local_files_matched=True,file_count=len(local)))
        if corrupt=='validation' and index==1: result['mode_validation_error']=''
        rp=put(directory/'RESULT.json',result)
        if index==0: parsed=loader.load('controller').normal_validator(text,result)
        elif index==1: parsed={'stock_leanchecker_exit_zero':True}
        else: parsed=loader.load('evidence').validate_audit(text,[SHAPE],set(f['base_catalog'])|{SHAPE},f['external_modules'])
        mp=put(directory/'PENDING.json',dict(protocol=PROTOCOL,status='NORMAL_SUCCEEDED_PENDING_GLOBAL' if index==0 else 'PROCESS_VALIDATED_PENDING_GLOBAL',
               identity=ident,result=rp,process_return=ret,validated=parsed,formal_acceptance=False,batch_post=None,P2_6_complete=False))
        s['pending_mode_receipts'].append(mp)
        total=map_summary(local)
        qa['modes'].append(dict(mode=mode,attempt=directory.name,identity=ident,actual_argv=actual,started_unix_ns=command['started_unix_ns'],
                               local_inputs=lp,marker=mp,command=cp,process_return=ret,result=rp,log=log,object=obj,**metrics,mode_validation_error=None,timings={},
                               local_D_count=len(local),local_D_bytes=total['bytes'],local_D_pin_map_digest=total['map_sha256']))
        members=[mp,cp,ret,rp,lp,log]
        if obj:
            members.append(obj)
            common.append(canon)
        common.extend(members)
        allpins.extend(local+members)
    return (a,f,b,s,qa,stage,canon), unique(allpins)


def seed_fixture(root):
    """A full-width synthetic Task1 certificate, with small real payloads for IO."""
    from pathlib import Path
    import generic_parent as p
    from generic_common import map_summary, pin_file, unique
    old = root / 'provider'
    b1 = old / 'b1'
    stage = b1 / 'batches/shapeArraysB1'
    def put(path, value=b'test'):
        path.parent.mkdir(parents=True, exist_ok=True)
        raw = value if isinstance(value, bytes) else json.dumps(value).encode()
        path.write_bytes(raw)
        return pin_file(path)

    members = [ROWS, *OLD, SHAPE, *('ImbalancedChen.Member'+str(i) for i in range(1639))]
    upcoming = ['ImbalancedChen.Upcoming'+str(i) for i in range(190)]
    order = [SHAPE, *members[-143:], *upcoming]
    sources = {name: put(b1/'project'/(name.replace('.', '/')+'.lean'), name.encode()) for name in members+upcoming}
    catalog = {name: dict(source=sources[name], selected_object=put(b1/'objects'/(name.replace('.', '/')+'.olean'))) for name in members}
    externals = ['AnalyticNumberTheory', 'ExternalLibrary',
                 *(f'Mathlib.Synthetic.M{i}' for i in range(513))]
    native = [put(b1/'objects'/(name.replace('.', '/')+'.olean'), name.encode()) for name in externals]
    native.extend(put(b1/'objects'/f'ImbalancedChen/Member{i}{suffix}')
                  for i in range(10) for suffix in ('.ir','.sig','.olean.private','.olean.server'))
    raws = [put(b1/'raw'/f'raw{i}.json') for i in range(2)]
    evidence = put(stage/'state/PRE-17.json')
    shape_normal = put(stage/'steps'/SHAPE/'normal/1-1/normal.olean')
    catalog[SHAPE].update(normal_success_artifact=shape_normal, origin='new_shape_B1_original_successful_modes')
    def records(owner):
        return [dict(owner=owner, mode=m, marker=put(old/'receipts'/owner/m/'PENDING.json'),
                     object=catalog[owner]['selected_object'] if m=='normal' else None) for m in MODES]
    shape_records = records(SHAPE)
    shape_records[0]['object'] = shape_normal
    base_barriers = [dict(module=n, status='original_pending_three_modes_forbidden' if n==ROWS else 'accepted_membership_forbidden',
                          forbidden_modes=MODES, **({'old_data_forbidden':True} if n in OLD else {}),
                          **({'original_mode_records':records(ROWS)} if n==ROWS else {})) for n in members if n!=SHAPE]
    barriers = p.barrier_union(base_barriers, {k:v for k,v in catalog.items() if k!=SHAPE}, shape_records)
    g = put(old/'graph.json', dict(entries={n:dict(source=sources[n]) for n in order}, topological_order=order))
    a = {k:put(old/k) for k in p.FIELDS-{'schema','status'}}
    a.update(b1_family=put(b1/'FAMILY.json'), b1_batch=put(stage/'BATCH.json'),
             b1_seal=put(stage/'state/BATCH_ACCEPTED.json'), b1_context=put(stage/'accepted-contexts'/(SHAPE+'.json')),
             graph=g, schema='cell06_generic_b1_authority_contract_v1',status='REAL_REVIEWED_B1_1643_AUTHORITY')
    cp = put(old/'contract.json',a)
    runtime = {'lean':put(old/'runtime/lean'), 'leanchecker':put(old/'runtime/leanchecker')}
    q = put(old/'qualification/evidence/pending')
    b1e = put(b1/'evidence/qualification/evidence/pending')
    old_g = put(old/'old-G')
    b1_g = put(b1/'base-G')
    env_lock = put(old/'env')
    base = put(b1/'BASE_CONTEXT.json')
    qualified = put(old/'qualified.json')
    cert = {k:[] for k in p.G_DOMAINS}
    cert.update(schema=p.CERT_SCHEMA, protocol=p.GENERIC_PROTOCOL, input_contract=cp, authority=a,
                accepted_context=a['b1_context'], accepted_seal=a['b1_seal'], accepted_parent=base, qualified_parent=qualified,
                project_closure=catalog, native_artifacts=native, project_sources=sources, runtime=runtime,
                environment={'sysroot':str(old/'runtime')}, lean_path=str(b1/'objects')+':'+str(old/'mathlib'),
                environment_lock=env_lock, external_modules=['Lean', *externals], graph=g, revision_report=a['revision_report'],
                copy_map=[dict(logical=q,physical=b1e,original_identity_preserved=True,independent_inode=True)],
                source_mappings=[], raw_inputs=raws, original_physical_G=[old_g], original_global_expected=map_summary([old_g]),
                b1_physical_G=[b1_g], b1_global_expected=map_summary([b1_g]), qualified_files=[q], qualified_observed_metadata=[qualified],
                evidence_pins=unique([evidence,b1e,shape_normal,base,*p.pin_refs(barriers),*p.pin_refs(a)]),
                authority_D_anchors=unique([cp,*p.pin_refs(a)]),
                catalog_pins=unique([*p.pin_refs(catalog),*native,*raws,env_lock,*runtime.values(),*sources.values()]),
                original_B1_mode_records=shape_records, all_mode_barriers=barriers, historical_failed_evidence=[],
                active_failed_releases=[], normal_search_roots=[str(stage)], verified_parent_formal_acceptance=True,
                formal_acceptance=False, executor_calls=0, Lean_commands=0, **dict.fromkeys(p.FALSE_FLAGS,False))
    cert['parent_global_expected'] = map_summary(x for k in p.G_DOMAINS for x in cert[k])
    return cert, put(root/'certificate.json',cert), [put(root/'static-control')]


def isolated_seed_store(root):
    """Load identical storage source at a disposable deployment root; only fixture bytes are used."""
    import importlib.util
    from pathlib import Path
    import generic_common
    target = root/'generic_common.py'
    target.write_bytes(Path(generic_common.__file__).read_bytes())
    spec = importlib.util.spec_from_file_location('isolated_seed_storage', target)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def audit_text(owner,project,external=('Lean',)):
    decl=dict(module=owner,name=owner+'.x',type='∀ n : Nat, n = n',axioms=['propext'],axiom=False,partial=False,unsafe=False)
    shared=dict(decl,name=project[0]+'.other',canonical_module=project[0],identical_metadata=True,
                proof_body_kernel_checked=True,identical_body=False)
    inv=dict(module=owner,environment=[decl['name']],shared=[shared['name']],serialized=[shared['name'],decl['name']])
    done=dict(module=owner,count=1,shared_count=1,serialized_count=2)
    return '\n'.join('P26_CELL06_AUDIT_'+key+' '+json.dumps(row,ensure_ascii=False) for key,row in
                     [('IMPORTS',project+list(external)),('DECL',decl),('SHARED',shared),('INVENTORY',inv),('COMPLETE',done)])


def _epoch_install(root):
    """Load identical private module bytes at a disposable synthetic installation."""
    import importlib.util
    from pathlib import Path
    import generic_common as c
    import generic_parent as p
    source=Path(__file__).parent
    install=root/'isolated'
    install.mkdir(mode=0o700)
    for name in ('generic_common','generic_parent','generic_engine','generic_source_loader'):
        (install/(name+'.py')).write_bytes((source/(name+'.py')).read_bytes())
    spec=importlib.util.spec_from_file_location('isolated_epoch_loader',install/'generic_source_loader.py')
    loader_module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loader_module)
    r=c.Reader()
    b1,r2=r.read(p.B1_LOCK),r.read(p.R2_LOCK)
    local={path.stem:c.pin_file(path) for path in install.glob('*.py')}
    loader=loader_module.SourceLoader({**b1['modules'],**local})
    loader.bind_predecessors(b1,r2)
    return loader.load('generic_engine'),install,[*local.values(),*b1['inputs'],p.B1_LOCK,p.R2_LOCK]


def epoch_fixture(root, *, wide=False):
    """Use a small anchored family or the full-width independent Task 2 synthetic seed."""
    from pathlib import Path
    import generic_common as c
    import generic_parent as p
    engine,install,controls=_epoch_install(root)
    family=install/'families/main'
    if wide:
        cert,cp,extra=seed_fixture(root/'wide-fixture')
        fp=engine.c._seed_verified(family,cp,cert,[*controls,*extra])
        return engine,dict(c.Reader().read(fp),_anchor=fp),family,Path(cert['normal_search_roots'][0])
    foreign=root/'old-stage'
    for path in [family.parent,family,foreign]: path.mkdir(mode=0o700)
    def put(path,value):
        if not path.parent.exists():
            for parent in reversed(path.parents):
                if not parent.exists(): parent.mkdir(mode=0o700)
        raw=value if type(value) is bytes else engine._raw(value)
        path.write_bytes(raw)
        return c.pin_file(path)
    for n in ('batches','home','tmp'): (family/n).mkdir(mode=0o700)
    members=[ROWS,*OLD,SHAPE]
    order=[*members,*['ImbalancedChen.Upcoming'+str(i) for i in range(22)]]
    copies=[]
    def pair(path,raw,role):
        relative=path.relative_to(family)
        logical=put(foreign/relative,raw)
        physical=put(path,raw)
        copies.append(dict(logical=logical,physical=physical,role=role,independent_inode=True,original_identity_preserved=True))
        return physical
    sources={n:pair(engine.module_path(family,'project',n,'.lean'),n.encode(),'project-source') for n in order}
    catalog={n:dict(source=sources[n],selected_object=pair(engine.module_path(family,'objects',n,'.olean'),
                    n.encode(),'accepted-object')) for n in members}
    restore={n:pair(engine.module_path(family,'restore-parent',n,'.olean'),n.encode(),'accepted-object-restore') for n in members}
    native=[pair(family/'objects/N.ir',b'ir','native')]
    raws=[pair(family/'raw'/str(i),b'raw','raw') for i in range(2)]
    cp=put(foreign/'certificate.json',b'synthetic-test-certificate')
    base=put(family/'BASE_CONTEXT.json',dict(project_closure=catalog,formal_acceptance=False,verified_parent_formal_acceptance=True))
    barriers=[dict(module=n,forbidden_modes=MODES,status='synthetic-test-membership') for n in members]
    bp=put(family/'ALL_MODE_BARRIERS.json',barriers)
    failures=put(family/'HISTORICAL_FAILED_EVIDENCE.json',[])
    transport=put(family/'TRANSPORT.json',dict(rows=copies))
    graph=put(foreign/'graph.json',dict(topological_order=order,entries={n:dict(source=sources[n]) for n in order}))
    runtime={k:put(foreign/'runtime'/k,b'never executable') for k in ('lean','leanchecker')}
    gd=put(foreign/'old-physical-G',b'Distinct physical old G')
    anchors=[cp,base,transport,bp,failures]
    baseline=put(family/'BASE_GLOBAL_INPUTS.json',c.unique([*p.pin_refs(copies),*anchors,*controls,*runtime.values(),gd,graph]))
    cold=put(family/'COLD_READBACK.json',dict(actual_matched=True,baseline=baseline,family_root=str(family)))
    f=dict(schema='cell06_generic_independent_family_v1',protocol=p.GENERIC_PROTOCOL,family_root=str(family),
           formal_acceptance=False,**dict.fromkeys(p.FALSE_FLAGS,False),certificate=cp,base_context=base,base_catalog=catalog,
           all_mode_barriers=barriers,all_mode_barriers_manifest=bp,historical_failed_evidence_manifest=failures,
           restore_parent_objects=restore,native_artifacts=native,raw_copies=raws,copy_map=copies,transport=transport,
           base_global_inputs=baseline,cold_readback=cold,code_pins=controls,authority_D_anchors=anchors,
           project_sources=sources,graph=graph,environment={'sysroot':str(foreign/'runtime')},runtime=runtime,
           lean_path=str(family/'objects')+':'+str(foreign/'tail'),external_modules=['Lean'],active_failed_releases=[],
           normal_search_roots=[str(foreign)],maximum_batch_size=8,concurrency=1,rss_gib=12,wall_seconds=2400,
           outer_limits=dict(memory_mb=13107,timeout_seconds=3600,cpu_threads=1))
    f['_anchor']=put(family/'FAMILY.json',f)
    return engine,f,family,foreign


def post_seed_authority_fixture(root):
    """Independent synthetic B1 documents and a genuine full-width synthetic cold projection."""
    import generic_common as c
    from pathlib import Path
    engine,install,controls=_epoch_install(root)
    # Resolve the parent in this installation's own verified module namespace.
    p=engine.__dict__['__builtins__']['__import__']('generic_parent',fromlist=['INPUT'])
    store=engine.c
    initial,_,_=seed_fixture(root/'synthetic-predecessors')
    r=c.Reader()
    def put(path,value):
        path=Path(path)
        path.parent.mkdir(parents=True,exist_ok=True,mode=0o700)
        path.write_text(json.dumps(value,ensure_ascii=False,allow_nan=False,separators=(',',':'))+'\n')
        return c.pin_file(path)
    a=dict(initial['authority'])
    old=Path(a['b1_family']['path']).parent
    stage=Path(a['b1_batch']['path']).parent
    raw=initial['raw_inputs']
    originals=initial['project_closure']
    old_catalog={n:e for n,e in originals.items() if n!=SHAPE}
    graph=r.read(a['graph'])
    base=initial['accepted_parent']
    # Seal/QA independently select the three receipt paths; marker contents supply the validated object.
    records=[]
    for mode in MODES:
        att=stage/'steps'/SHAPE/mode/'original'
        pins={k:put(att/(k+'.json'),{'fixture':k}) for k in p.RECEIPTS if k!='marker'}
        validated={'fixture_mode':mode}
        marker=put(att/'PENDING.json',dict(validated=validated))
        records.append(dict(owner=SHAPE,mode=mode,marker=marker,validated=validated,
                            object=originals[SHAPE]['normal_success_artifact'] if mode=='normal' else None,**pins))
    oldbarriers=initial['all_mode_barriers'][:-1]
    barriers=p.barrier_union(oldbarriers,old_catalog,records)
    q={k:initial[k] for k in ('original_physical_G','original_global_expected','qualified_files','qualification_input_pins',
                              'original_pending_local_D','original_epoch_pins')}
    q.update(copy_map=[],source_mappings=[],observed_metadata_pins=[])
    qp=put(old.parent/'qualified.json',q)
    old_baseline=put(old/'BASE_GLOBAL_INPUTS.json',initial['b1_physical_G'])
    old_cold=put(old/'COLD_READBACK.json',{})
    old_d=put(old.parent/'upstream-D.json',{})
    f={k:initial[k] for k in ('runtime','environment','environment_lock','lean_path','external_modules','native_artifacts','project_sources','copy_map')}
    f.update(family_root=str(old),base_context=base,certificate=qp,base_catalog=old_catalog,all_mode_barriers=oldbarriers,
             base_global_inputs=old_baseline,cold_readback=old_cold,raw_copies=raw,authority_D_anchors=[old_d],normal_search_roots=[])
    a['b1_family']=put(old/'FAMILY.json',f)
    helper=put(stage/'helper.json',{})
    whitelist=put(stage/'WHITELIST.json',[SHAPE])
    static=[helper,whitelist,old_cold]
    spec=dict(protocol=p.PROTOCOL,family=a['b1_family'],parent_context=base,baseline=old_baseline,prefix_inputs=[base],batch_static=static)
    selector=put(stage/'GLOBAL_INPUTS.json',spec)
    b=dict(owners=[SHAPE],family=a['b1_family'],parent_context=base,global_inputs=selector,helpers=[helper],whitelist=whitelist)
    a['b1_batch']=put(stage/'BATCH.json',b)
    b1g=p.selector_union(spec,r.read(old_baseline),a['b1_family'],a['b1_batch'],selector,old_baseline,base,static)
    s=dict(protocol=p.PROTOCOL,status='BATCH_ACCEPTED',formal_acceptance=True,P2_6_complete=False,global_validation_scope='batch_boundary',
           owners=[SHAPE],family=a['b1_family'],batch=a['b1_batch'],parent_context=base,pending_mode_receipts=[m['marker'] for m in records])
    a['b1_seal']=put(stage/'state/BATCH_ACCEPTED.json',s)
    ctx=dict(schema='shape_b1_accepted1643_context_v1',protocol=p.PROTOCOL,family=a['b1_family'],batch=a['b1_batch'],
             batch_seal=a['b1_seal'],accepted_parent=base,project_closure=originals,native_artifacts=f['native_artifacts'],
             runtime=f['runtime'],lean_path=f['lean_path'],qualified_parent=qp,accepted_new_modules=[SHAPE],
             formal_acceptance=True,**dict.fromkeys(p.FALSE_FLAGS,False))
    a['b1_context']=put(stage/'accepted-contexts'/(SHAPE+'.json'),ctx)
    qa=dict(schema='p26_b1_actual_run_independent_acceptance_review_v1',status='ACCEPTED_B1_CONTEXT_1643',
            counts=dict(Critical=0,Important=0,Minor=0),context=a['b1_context'],seal=a['b1_seal'],family=a['b1_family'],
            batch=a['b1_batch'],accepted_parent=base,formal_acceptance=True,B1_formal_acceptance_verified=True,
            new_context_usable_as_accepted_parent=True,**dict.fromkeys(p.FALSE_FLAGS,False),
            modes=[{k:m[k] for k in ('mode',*p.RECEIPTS,'object')} for m in records],canonical_object=originals[SHAPE]['selected_object'],
            normal_success_artifact=records[0]['object'],G_selector=selector,G_expected_metadata=c.map_summary(b1g),actual_global_maps_equal=True)
    a['b1_actual_review']=put(old.parent/'b1_actual_review',qa)
    ip=put(old.parent/'contract.json',a)
    evidence=c.unique([old_d,qp,*p.pin_refs(records),*p.pin_refs(a)])
    fixed_d=c.unique([old_d,*p.pin_refs(a),ip])
    cert={**initial,'authority':a,'input_contract':ip,'accepted_context':a['b1_context'],'accepted_seal':a['b1_seal'],
          'accepted_parent':base,'qualified_parent':qp,'original_B1_mode_records':records,'all_mode_barriers':barriers,
          'b1_physical_G':b1g,'b1_global_expected':c.map_summary(b1g),'qualified_observed_metadata':[], 'authority_D_anchors':fixed_d,
          'evidence_pins':evidence,'catalog_pins':c.unique([*p.pin_refs(originals),*p.pin_refs(f['copy_map']),*f['project_sources'].values(),
                       *f['native_artifacts'],*f['runtime'].values(),*raw,f['environment_lock']]),
          'source_mappings':[dict(module=SHAPE,graph_logical_source=graph['entries'][SHAPE]['source'],
                                  compiled_physical_source=f['project_sources'][SHAPE],same_original_bytes=True,identities_interchanged=False)],
          'normal_search_roots':sorted({str(old.parents[1]),str(old/'batches')})}
    cert['parent_global_expected']=c.map_summary(x for domain in p.G_DOMAINS for x in cert[domain])
    cp=put(install/'certificates/first.json',cert)
    audit=dict(source_certificate=cp,input_contract=ip,collector_calls=1,executor_calls=0,max_process_rss_kib_before=1,
               max_process_rss_kib_after=2,input_block_operations=0,reconstruction_and_comparison_seconds=1.0)
    family=install/'families/main'
    fp=store._seed_verified(family,cp,cert,controls,revalidation=audit)
    return engine,p,family,r.read(fp),cert,ip,{k:a[k]['sha256'] for k in p.FIXED},c.map_summary(evidence)
