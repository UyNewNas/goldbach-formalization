import hashlib,json,os,pathlib,re,subprocess,sys,tomllib
runner=pathlib.Path(os.environ['GITHUB_WORKSPACE'])
root=pathlib.Path(os.environ['PROJECT'])
logs=pathlib.Path(os.environ['LOGS'])
manifest=json.loads(pathlib.Path(__file__).with_name('candidate.json').read_text())
ref=manifest['source_commit']
assert ref==os.environ['SOURCE_COMMIT']
targets=manifest['targets']
assert targets==['ImbalancedChen.Part3ActualOuterFourierTail']
mods={x['module']:x for x in manifest['project_sources']}
assert len(mods)==len(manifest['project_sources'])==88
lint={x['path']:x for x in manifest['dependency_lint_overlay']['rows']}
assert set(lint)=={'ImbalancedChen/OrderedBad.lean','ImbalancedChen/PowerErrorBudget.lean','ImbalancedChen/HalfProductGeometry.lean','ImbalancedChen/LogCutoffError.lean','ImbalancedChen/FiniteSieveModel.lean','ImbalancedChen/HalfProductMassSplit.lean','ImbalancedChen/MassLogIntegral.lean','ImbalancedChen/CoprimeRecentering.lean','ImbalancedChen/TotientReciprocalBudget.lean','ImbalancedChen/BoundaryGridBudget.lean','ImbalancedChen/HalfProductMassError.lean','ImbalancedChen/BoundaryCellContainment.lean','ImbalancedChen/HalfProductMassLimit.lean','ImbalancedChen/ActualGridEnvelopes.lean','ImbalancedChen/PrimeRectanglePrefixes.lean','ImbalancedChen/ResidueSelectorBudget.lean','ImbalancedChen/PanProductGrid.lean'}
assert set(lint)<={r['path'] for r in mods.values()}
mode=sys.argv[1]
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

def visit(m):
    if m in seen or not m.startswith('ImbalancedChen.'):return
    assert m in mods,m
    seen.add(m)
    for n in mods[m]['imports']:visit(n)
    modules.append(m)
seen=set();modules=[]
for m in targets:visit(m)
assert seen==set(mods)
if mode=='stage':
    git=['git','-C',str(runner/'candidate')]
    assert subprocess.check_output(git+['rev-parse','HEAD'],text=True).strip()==ref
    root.mkdir(); logs.mkdir()
    for p,digest in manifest['config'].items():
        f=root/p
        f.write_bytes(subprocess.check_output(git+['cat-file','blob',ref+':'+p]))
        assert sha(f)==digest,p
    for m in modules:
        rec=mods[m]; rel=name_path(m)
        assert rec['path']==str(rel)
        b=subprocess.check_output(git+['cat-file','blob',ref+':'+str(rel)])
        assert len(b)==rec['bytes'] and hashlib.sha256(b).hexdigest()==rec['sha256'],m
        assert imports(b.decode())==rec['imports'],m
        if m in targets:
            p=manifest['patch']
            o,n=p['before'].encode(),p['after'].encode()
            assert blob(b)==p['original_blob'] and b.count(o)==1 and b.count(n)==0
            b=b.replace(o,n,1); assert blob(b)==p['effective_blob']
            assert hashlib.sha256(b.replace(n,o,1)).hexdigest()==rec['sha256']
            q=p['diagnosed_lint']
            lines=b.decode().split('\n')
            i=q['line']-1
            assert lines[i]==q['before'] and q['before']!=q['after']
            lines[i]=q['after']
            b='\n'.join(lines).encode()
            assert blob(b)==q['effective_blob'] and hashlib.sha256(b).hexdigest()==q['effective_sha256']
            assert imports(b.decode())==rec['imports']
        row=lint.get(str(rel))
        if row:
            assert m not in targets
            assert blob(b)==row['base_blob'] and hashlib.sha256(b).hexdigest()==row['base_sha256']
            lines=b.decode().split('\n')
            for ix,(old,new) in row['edits'].items():
                i=int(ix)-1
                assert lines[i]==old and old!=new
                lines[i]=new
            effective='\n'.join(lines).encode()
            assert blob(effective)==row['post_blob'] and hashlib.sha256(effective).hexdigest()==row['post_sha256']
            assert imports(effective.decode())==rec['imports']
            for ix,(old,new) in row['edits'].items():
                i=int(ix)-1
                assert lines[i]==new
                lines[i]=old
            assert '\n'.join(lines).encode()==b
            b=effective
        f=root/rel; f.parent.mkdir(parents=True,exist_ok=True); f.write_bytes(b)
    (logs/'SOURCE_BINDING.json').write_bytes(pathlib.Path(__file__).with_name('candidate.json').read_bytes())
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
    assert all('.lake/build/lib/lean/'+m.replace('.','/')+'.olean' in before for m in modules)
    records=[json.loads(l) for l in (logs/'runtime/compiler-commands.jsonl').read_text().splitlines()]
    for row in records:
        if row['cwd']==str(root):
            row['command']=[str(root/'CandidateAudit.lean') if a=='CandidateAudit.lean' else a for a in row['command']]
    obs=assert_runtime_options(records,{str(root/name_path(m)) for m in modules}|{str(root/'CandidateAudit.lean')})
    (logs/'PROJECT_LEAN_OPTIONS_ACTUAL.json').write_text(json.dumps(obs,sort_keys=True,indent=2))
    lines=(logs/'batch-types.log').read_text().splitlines()
    def get(prefix):return [json.loads(s.removeprefix(prefix)) for s in lines if s.startswith(prefix)]
    ds=get('P0_ROUND6_DECL ')
    inv=get('P0_ROUND6_SERIALIZED ')
    names={'ImbalancedChen.Part3.ActualOuterFourierTail20261129.'+n for n in ('two_branch_half_norm_le','finite_weighted_two_branch_tail')}
    assert len(ds)==manifest['new_owner_count']==2 and {d['name'] for d in ds}==names
    assert len(inv)==1 and inv[0]['module']==targets[0]
    assert names==set(inv[0]['serialized_constant_names'])==set(inv[0]['environment_constant_names'])
    assert all(d['module']==targets[0] and not any(d[k] for k in ('is_unsafe','is_partial','is_axiom')) and set(d['axioms'])<={'Classical.choice','Quot.sound','propext'} and all(d[k].strip() and '⋯' not in d[k] for k in ('type','readable_type')) for d in ds)
    replay=[s.removeprefix('replaying ') for s in (logs/'batch-checker.log').read_text().splitlines() if s.startswith('replaying ')]
    assert replay==targets
    (logs/'OUTER_DIAGNOSTIC.json').write_text(json.dumps(dict(status='PASS_FINITE_OUTER_BRIDGE_ONLY',source_commit=ref,modules=modules,replay_targets=targets,owned_names=sorted(names),whole_P3_1_accepted=False),indent=2))
else:raise SystemExit('unexpected mode')
