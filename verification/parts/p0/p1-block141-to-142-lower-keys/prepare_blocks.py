import hashlib,json,os,pathlib,re,subprocess,sys,tomllib
from collections import Counter
runner=pathlib.Path(os.environ['GITHUB_WORKSPACE'])
root=pathlib.Path(os.environ['PROJECT'])
logs=pathlib.Path(os.environ['LOGS'])
mode=sys.argv[1]
scope=pathlib.Path(__file__).with_name('scope.json')
manifest=json.loads(scope.read_text())
ref=manifest['owner']
assert ref==os.environ['SOURCE_COMMIT']=='5f04a1124ddd9fb448926c4791a5078c0e59a6b2'
targets=manifest['targets']
assert targets==["ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock141","ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock142","ImbalancedChen.P1HistoricalFifthTypedBaseGeometryBlocks141142"]
rows={d['module']:d for d in manifest['rows']}
assert len(rows)==len(manifest['rows'])==70
config=manifest['config']
project_limits=('warningAsError=true','maxRecDepth=50000','maxHeartbeats=40000000')
def blob(b): return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def name_path(m): return pathlib.Path(m.replace('.','/')+'.lean')
def imports(text):
    # Lean nested block comments must not create phantom imports.
    text=re.sub(r'--[^\n]*','',text)
    while '/-' in text:
        start=text.index('/-');depth=1;i=start+2
        while depth and i<len(text):
            if text[i:i+2]=='/-':depth+=1;i+=2
            elif text[i:i+2]=='-/':depth-=1;i+=2
            else:i+=1
        assert depth==0
        text=text[:start]+' '+text[i:]
    return [m for line in text.splitlines() if re.match(r'^\s*(?:public\s+)?import\s',line) for m in re.sub(r'^\s*(?:public\s+)?import\s+','',line).split()]
def snapshot():
    paths=[root/'lean-toolchain',root/'lakefile.toml',root/'lake-manifest.json']
    paths+=list(root.glob('ImbalancedChen/**/*.lean')) + list(root.glob('.lake/build/lib/lean/**/*.olean*')) + list(root.glob('.lake/packages/*/.lake/build/lib/lean/**/*.olean*'))
    return {str(p.relative_to(root)):sha(p) for p in sorted(paths) if p.is_file()}
def assert_runtime_options(records, expected):
    actual={}
    for e in records:
        if e['tool']!='lean':
            continue
        args=e['command'][1:]
        files=[p for p in args if p in expected]
        if not files:
            continue
        assert len(files)==1
        assert args[:3]==['-t0','-j2','-M12288'],(files,args[:3])
        settings=[]
        for i,arg in enumerate(args):
            if arg=='-D':
                assert i+1<len(args)
                settings.append(args[i+1])
            elif arg.startswith('-D'):
                settings.append(arg[2:])
        for opt in project_limits:
            key=opt.split('=',1)[0]
            assert [x for x in settings if x.split('=',1)[0]==key]==[opt],(files,key,settings)
        actual[files[0]]=actual.get(files[0],0)+1
    assert set(actual)==expected, sorted(expected-set(actual))
    return actual



active=set()
done=set()
modules=[]
def visit(m):
    if m in done or not m.startswith('ImbalancedChen.'):return
    assert m in rows and m not in active,m
    active.add(m)
    for n in rows[m]['imports']:visit(n)
    active.remove(m)
    done.add(m)
    modules.append(m)
for target in targets:visit(target)
assert done==set(rows)
if mode=='stage':
    git=['git','-C',str(runner/'candidate')]
    assert subprocess.check_output(git+['rev-parse','HEAD'],text=True).strip()==ref
    root.mkdir()
    logs.mkdir()
    for p,digest in config.items():
        f=root/p
        original=subprocess.check_output(git+['cat-file','blob',ref+':'+p])
        if p=='lakefile.toml':
            line=b'moreLeanArgs = ["-DmaxRecDepth=100000", "-DmaxHeartbeats=4000000"]\n'
            assert original.count(line)==1
            assert original.replace(line,b'')==(runner/p).read_bytes()
            original=(runner/p).read_bytes()
        f.write_bytes(original)
        assert sha(f)==digest,p
    for m in modules:
        d=rows[m]
        b=subprocess.check_output(git+['cat-file','blob',ref+':'+d['path']])
        assert len(b)==d['bytes'] and blob(b)==d['blob'] and hashlib.sha256(b).hexdigest()==d['sha256'],m
        src=b.decode()
        assert imports(src)==d['imports'],(m,imports(src),d['imports'])
        if 'edits' in d:
            lines=src.split('\n')
            for i,(old,new) in d['edits'].items():
                ix=int(i)-1
                assert lines[ix]==old and old!=new
                lines[ix]=new
            effective='\n'.join(lines).encode()
            assert blob(effective)==d['effective_blob'] and hashlib.sha256(effective).hexdigest()==d['effective_sha256']
            assert imports(effective.decode())==d['imports']
            for i,(old,new) in d['edits'].items():
                ix=int(i)-1
                assert lines[ix]==new
                lines[ix]=old
            assert '\n'.join(lines).encode()==b
            b=effective
        dest=root/name_path(m)
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(b)
    immutable_raw=["061a4260eb2c511b6433792d8fcae0125d510968","17a44a4c581144b2c2588b8c0fc32f35e8a6d3c7"]
    for m,expected_blob,n in zip(targets[:2],immutable_raw,(141,142),strict=True):
        row=rows[m]
        assert 'edits' not in row and row['blob']==expected_blob
        raw=(root/name_path(m)).read_text()
        assert sum(line.startswith('  ⟨') for line in raw.splitlines())== (2048 if n==141 else 1817)
        assert f'rows {n*2048} through {min((n+1)*2048-1,292632)}, in order.' in raw
    (logs/'SOURCE_BINDING.json').write_bytes(scope.read_bytes())
elif mode=='bind_project_runtime':
    c=root/'lakefile.toml'
    old=c.read_bytes()
    assert old.endswith(b'name = "ImbalancedChen"\n')
    new=old+b'moreLeanArgs = ["-DwarningAsError=true", "-DmaxRecDepth=50000", "-DmaxHeartbeats=40000000"]\n'
    conf=tomllib.loads(new.decode())
    assert conf['lean_lib'][0].pop('moreLeanArgs')==['-D'+o for o in project_limits]
    assert conf==tomllib.loads(old.decode())
    c.write_bytes(new)
    (logs/'PROJECT_LEAN_OPTIONS.json').write_text(json.dumps(dict(original_config_blob=blob(old),effective_config_blob=blob(new),cli_options=project_limits)))
elif mode=='prepare':
    source=runner/'verification/parts/p0/p5-original-common-brun-power-reserve-api/Round6AuditTemplate.lean'
    assert blob(source.read_bytes())=='5a69afa2fb5034594ad5b7ef7b9443793483cf01'
    audit=source.read_text();audit=audit[audit.index('set_option pp.all'):]
    start=audit.index('  let modules := #[');end=audit.index('  let allowed :=',start)
    audit=audit[:start]+'  let modules := #['+','.join('`'+m for m in targets)+']\n'+audit[end:]
    audit=audit.replace('  if names.contains finalBridge then\n    throwError "Final bridge must not be included in the owned-module census"\n','').replace('(names.push finalBridge).qsort','names.qsort')
    start=audit.index('    if name == finalBridge then');end=audit.index('  for (m, count) in counts do',start)
    audit=audit[:start]+'    liftIO <| IO.println s!"P0_ROUND6_DECL {record.compress}"\n'+audit[end:]
    audit='\n'.join('import '+m for m in targets)+'\nimport Lean.Util.CollectAxioms\n'+audit
    audit+='\nnamespace P1GeometryExactTypeAudit\n'
    for n in (141,142):
        audit+=f'example : (∀ row ∈ ImbalancedChen.Data.P1HistoricalFifthSavedDataBlock{n}.rows.toList, ImbalancedChen.P1HistoricalFifthTypedBaseGeometry.LowerKeyBounds row) := ImbalancedChen.P1HistoricalFifthTypedBaseGeometry.block{n}_lower_key_bounds\n'
    audit+='end P1GeometryExactTypeAudit\n'
    (root/'CandidateAudit.lean').write_text(audit)
    (logs/'modules.txt').write_text('\n'.join(modules)+'\n')
elif mode=='snapshot':
    (logs/'BATCH_OBJECTS_BEFORE.json').write_text(json.dumps(snapshot(),sort_keys=True))
elif mode=='verify':
    before=json.loads((logs/'BATCH_OBJECTS_BEFORE.json').read_text())
    assert before==snapshot()
    for m in modules:
        assert before[str(name_path(m))]==rows[m].get('effective_sha256',rows[m]['sha256'])
        assert '.lake/build/lib/lean/'+m.replace('.','/')+'.olean' in before
    records=[json.loads(l) for l in (logs/'runtime/compiler-commands.jsonl').read_text().splitlines()]
    for row in records:
        if row['cwd']==str(root):
            row['command']=[str(root/'CandidateAudit.lean') if a=='CandidateAudit.lean' else a for a in row['command']]
    obs=assert_runtime_options(records,{str(root/name_path(m)) for m in modules}|{str(root/'CandidateAudit.lean')})
    (logs/'PROJECT_LEAN_OPTIONS_ACTUAL.json').write_text(json.dumps(obs,sort_keys=True,indent=2))
    lines=(logs/'batch-types.log').read_text().splitlines()
    def get(prefix):return [json.loads(s.removeprefix(prefix)) for s in lines if s.startswith(prefix)]
    all_ds=get('P0_ROUND6_DECL ')
    all_inv=get('P0_ROUND6_SERIALIZED ')
    assert len(all_ds)==6 and len(all_inv)==3
    inventories={inv['module']:inv for inv in all_inv}
    declarations={d['module']:d for d in all_ds if d['module']!=targets[2]}
    assert set(inventories)==set(targets) and set(declarations)==set(targets[:2])
    details={}
    for target in targets[:2]:
        inv,d=inventories[target],declarations[target]
        owner=target+'.rows'
        assert d['name']==owner and d['kind']=='definition'
        assert inv['has_data'] and inv['import_all'] and inv['serialized_constant_count']==1
        assert [owner]==inv['serialized_constant_names']==inv['environment_constant_names']
        assert not any(d[k] for k in ('is_unsafe','is_partial','is_axiom'))
        assert set(d['axioms'])<={'Classical.choice','Quot.sound','propext'}
        assert all(d[k]=='Array.{0} ImbalancedChen.P1OriginalPrefixRowDecodeSoundness.FifthWireRow'
                   for k in ('type','readable_type'))
        generated=inv['extra_codegen_names']
        assert len(generated)==len(set(generated))==inv['extra_codegen_name_count']
        assert owner not in generated
        rx=re.compile(re.escape(owner)+r'\.(?:_closed_(0|[1-9][0-9]*)|_lam_(0|[1-9][0-9]*)(\._boxed)?)')
        closed,plain,boxed=set(),set(),set()
        for name in generated:
            match=rx.fullmatch(name)
            assert match is not None,(target,name)
            c,l,b=match.groups()
            if c is not None:closed.add(int(c))
            elif b is None:plain.add(int(l))
            else:boxed.add(int(l))
        assert closed==set(range(len(closed))) and plain==boxed==set(range(len(plain)))
        details[target]={'declaration':d,'closed_helpers':len(closed),'lambda_helpers':len(plain),
                         'object_sha256':before['.lake/build/lib/lean/'+target.replace('.','/')+'.olean']}
    owned=[x for x in all_ds if x['module']==targets[2]]
    public={f'ImbalancedChen.P1HistoricalFifthTypedBaseGeometry.block{n}_lower_key_bounds' for n in (141,142)}
    # 'decide +kernel' emits one serialized proof theorem per original declaration.
    # Check the exact names observed in run 46490483996, not a prefix allowance.
    helpers={name+'._proof_1_1' for name in public}
    expected=public|helpers
    gi=inventories[targets[2]]
    assert gi['has_data'] and gi['import_all'] and gi['serialized_constant_count']==4
    assert len(owned)==4 and {x['name'] for x in owned}==expected
    assert set(gi['serialized_constant_names'])==set(gi['environment_constant_names'])==expected
    assert gi['extra_codegen_name_count']==0 and not gi['extra_codegen_names']
    by_name={d['name']:d for d in owned}
    for name in public:
        a,h=by_name[name],by_name[name+'._proof_1_1']
        assert (a['type'],a['readable_type'])==(h['type'],h['readable_type'])
    for d in owned:
        assert d['kind']=='theorem' and not any(d[k] for k in ('is_unsafe','is_partial','is_axiom'))
        assert d['axioms']==['propext']
    details[targets[2]]={'declarations':owned,'object_sha256':before['.lake/build/lib/lean/'+targets[2].replace('.','/')+'.olean']}
    replay=[s.removeprefix('replaying ') for s in (logs/'batch-checker.log').read_text().splitlines() if s.startswith('replaying ')]
    assert replay==targets,replay
    report=dict(status='PASS_BLOCK141_TO_142_RAW_AND_LOWER_KEYS',source_commit=ref,modules=modules,
                exact_targets=details,replay_targets=targets,source_bytes_unchanged=True,
                row_range_zero_based=[288768,292632],archive_index_accepted=False,
                scoped_lower_keys_accepted=True,full_typed_geometry_accepted=False,whole_P1_accepted=False)
    (logs/'BLOCK141_TO_142_GEOMETRY_DIAGNOSTIC.json').write_text(json.dumps(report,indent=2))
    print(json.dumps(report))
else:raise SystemExit('unexpected mode')
