import hashlib,json,os,pathlib,re,subprocess,sys,tomllib
from collections import Counter
runner=pathlib.Path(os.environ['GITHUB_WORKSPACE'])
root=pathlib.Path(os.environ['PROJECT'])
logs=pathlib.Path(os.environ['LOGS'])
mode=sys.argv[1]
scope=pathlib.Path(__file__).with_name('scope.json')
manifest=json.loads(scope.read_text())
ref=manifest['owner']
assert ref==os.environ['SOURCE_COMMIT']=='0d5423b8e24f9aa9b58ca053178ff6e5118d6a6f'
targets=manifest['targets']
assert targets==['ImbalancedChen.P5OriginalRestoreThirdEnvelope']
rows={d['module']:d for d in manifest['rows']}
assert len(rows)==len(manifest['rows'])==143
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
        f.write_bytes(original)
        assert sha(f)==digest,p
    for m in modules:
        d=rows[m]
        b=subprocess.check_output(git+['cat-file','blob',ref+':'+d['path']])
        assert len(b)==d['bytes'] and blob(b)==d['blob'] and ('sha256' not in d or hashlib.sha256(b).hexdigest()==d['sha256']),m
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
    assert rows[targets[0]]['blob']=='98ab02fcefee0429399c6d1e346dfb4967fc791e'
    assert 'edits' not in rows[targets[0]]
    receipt=[dict(d, effective_sha256=sha(root/name_path(m))) for m,d in rows.items()]
    (logs/'SOURCE_BINDING.json').write_text(json.dumps(dict(manifest,rows=receipt),indent=2))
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
    (root/'CandidateAudit.lean').write_text(audit)
    (logs/'modules.txt').write_text('\n'.join(modules)+'\n')
elif mode=='snapshot':
    (logs/'BATCH_OBJECTS_BEFORE.json').write_text(json.dumps(snapshot(),sort_keys=True))
elif mode=='verify':
    before=json.loads((logs/'BATCH_OBJECTS_BEFORE.json').read_text())
    assert before==snapshot()
    bound={d['module']:d for d in json.loads((logs/'SOURCE_BINDING.json').read_text())['rows']}
    assert set(bound)==set(rows)
    for m in modules:
        assert before[str(name_path(m))]==bound[m]['effective_sha256']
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
    assert len(all_inv)==1 and all_inv[0]['module']==targets[0]
    inv=all_inv[0]
    assert inv['has_data'] and inv['import_all']
    names=[d['name'] for d in all_ds]
    assert len(names)==len(set(names))==inv['serialized_constant_count']
    assert set(names)==set(inv['serialized_constant_names'])==set(inv['environment_constant_names'])
    theorems={'lowerTent_eq_two','tent_le_upper','third_tent_le_boxUpper','third_W_le_boxUpper',
              'boxed_cap3_le','actual_boxed_third_trace_le'}
    definitions={'tentUpper','thirdMasks','thirdBoxUpper'}
    private={'thirdMasks_nonempty','left_eval','right_eval','selected_third_le'}
    public_seen=set()
    private_seen=set()
    extras=[]
    for d in all_ds:
        name=d['name']
        assert d['module']==targets[0] and d['type'] and d['readable_type']
        assert not any(d[k] for k in ('is_unsafe','is_partial','is_axiom'))
        assert set(d['axioms']) <= {'propext','Classical.choice','Quot.sound'}
        suffix=name.removeprefix(targets[0]+'.')
        if suffix in theorems | definitions:
            assert d['kind']==('theorem' if suffix in theorems else 'definition')
            public_seen.add(suffix)
        elif name.startswith('_private.'+targets[0]+'.'):
            m=re.fullmatch(r'_private\.'+re.escape(targets[0])+r'\.\d+\.'+
                re.escape(targets[0])+r'\.([A-Za-z_]+)',name)
            if m and m[1] in private:
                assert d['kind']=='theorem' and m[1] not in private_seen
                private_seen.add(m[1])
            else:
                extras.append(name)
        else:
            extras.append(name)
    print(json.dumps(dict(expected_public=sorted(theorems|definitions), public=sorted(public_seen),
        private=sorted(private_seen), additional_serialized=extras,
        codegen=inv['extra_codegen_names'])))
    assert public_seen==theorems|definitions and private_seen==private and not extras
    cg=inv['extra_codegen_names']
    assert len(cg)==len(set(cg))==inv['extra_codegen_name_count'] and not set(cg)&set(names)
    assert all(name.startswith(tuple(targets[0]+'.'+d+'.' for d in definitions)) for name in cg)
    replay=[x.removeprefix('replaying ') for x in (logs/'batch-checker.log').read_text().splitlines()
            if x.startswith('replaying ')]
    assert replay==targets,replay
    report=dict(status='PASS_F072_THIRD_ENVELOPE_ONLY',source_commit=ref,modules=modules,
                declarations=all_ds,inventory=inv,replay_targets=targets,
                target_source_unchanged=True, original_complete_bank_accepted=False,
                full_F072_F073_accepted=False, whole_P5_accepted=False)
    (logs/'F072_THIRD_ENVELOPE_DIAGNOSTIC.json').write_text(json.dumps(report,indent=2))
    print(json.dumps(report))
else:raise SystemExit('unexpected mode')
