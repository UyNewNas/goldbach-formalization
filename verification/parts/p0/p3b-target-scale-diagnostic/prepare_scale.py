import hashlib,json,os,pathlib,re,subprocess,sys,tomllib
runner=pathlib.Path(os.environ['GITHUB_WORKSPACE'])
root=pathlib.Path(os.environ['PROJECT'])
logs=pathlib.Path(os.environ['LOGS'])
ref='5a93e1fede9c8f0408ce63f81ef669ec75c9815d'
assert ref==os.environ['SOURCE_COMMIT']
targets=['ImbalancedChen.P3BTargetScale']
modules=targets
mode=sys.argv[1]
config={"lean-toolchain":"62c2d9c0fc1ec4c67e151c11eff41ca004ef38e179cf9476c230406e6defedef","lakefile.toml":"b47ab03272d3a7ba7b57b44c279f1e1fe4c5b4702bc9290d1030011e2116d254","lake-manifest.json":"35a9ca6f6feae3af4b1a74b6ad185e6b723702d47cc1ed41f7952bf67f28a849"}
edits=[["    simpa only [div_one] using hlimRaw","    change Tendsto (fun N : ℕ =>\n      ((Nat.ceil (c * (N : ℝ)) : ℝ) / (N : ℝ)) /\n        (Real.log (Nat.ceil (c * (N : ℝ)) : ℝ) /\n          Real.log (N : ℝ))) atTop (𝓝 (c / 1)) at hlimRaw\n    simpa only [div_one] using hlimRaw"],["  field_simp [hlogN, hlogC, hNR]\n  ring","  field_simp [hlogN, hlogC, hNR]"]]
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


if mode=='stage':
    git=['git','-C',str(runner/'candidate')]
    assert subprocess.check_output(git+['rev-parse','HEAD'],text=True).strip()==ref
    root.mkdir()
    logs.mkdir()
    for p,digest in config.items():
        f=root/p
        f.write_bytes(subprocess.check_output(git+['cat-file','blob',ref+':'+p]))
        assert sha(f)==digest,p
    origin='docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BTargetScale.lean'
    before=subprocess.check_output(git+['cat-file','blob',ref+':'+origin])
    assert blob(before)=='5c1ec61d0ebdfc642f41bd113ccf25054dce169d'
    original=before.decode()
    assert imports(original)==['Mathlib.Analysis.SpecificLimits.Basic','Mathlib.Tactic']
    s=original
    for old,new in edits:
        assert s.count(old)==1 and s.count(new)<=1
        s=s.replace(old,new,1)
    for old,new in reversed(edits):
        assert s.count(new)==1
    b=s.encode()
    assert blob(b)=='12abfd91c652e4ca05cf32eb9e05aaeaa264b1cb'
    assert hashlib.sha256(b).hexdigest()=='a6a33f8a467cd57dbda806d40a355ce498647f1c819dd35b60b73f6cc1615ddc'
    assert imports(s)==imports(original)
    import difflib
    (logs/'target-scale.patch').write_text(''.join(difflib.unified_diff(original.splitlines(True),s.splitlines(True),fromfile=origin,tofile='ImbalancedChen/P3BTargetScale.lean')))
    f=root/name_path(targets[0])
    f.parent.mkdir()
    f.write_bytes(b)
    (logs/'SOURCE_BINDING.json').write_text(json.dumps(dict(source_commit=ref,source_path=origin,original_blob=blob(before),effective_blob=blob(b),effective_sha256=sha(f),config=config,imports=imports(s)),indent=2))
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
    base=["tendsto_ceil_const_mul_div_natCast","tendsto_log_ceil_const_mul_div_log","tendsto_massScale_ceil_const_mul_ratio"]
    names={targets[0]+'.'+n for n in base}
    private={'tendsto_natural_log','tendsto_linear_argument'}
    before=json.loads((logs/'BATCH_OBJECTS_BEFORE.json').read_text())
    assert before==snapshot()
    assert '.lake/build/lib/lean/'+targets[0].replace('.','/')+'.olean' in before
    records=[json.loads(l) for l in (logs/'runtime/compiler-commands.jsonl').read_text().splitlines()]
    for row in records:
        if row['cwd']==str(root):
            row['command']=[str(root/'CandidateAudit.lean') if a=='CandidateAudit.lean' else a for a in row['command']]
    obs=assert_runtime_options(records,{str(root/name_path(targets[0])),str(root/'CandidateAudit.lean')})
    (logs/'PROJECT_LEAN_OPTIONS_ACTUAL.json').write_text(json.dumps(obs,sort_keys=True,indent=2))
    lines=(logs/'batch-types.log').read_text().splitlines()
    def get(prefix):return [json.loads(s.removeprefix(prefix)) for s in lines if s.startswith(prefix)]
    ds=get('P0_ROUND6_DECL ')
    inv=get('P0_ROUND6_SERIALIZED ')
    actual={d['name'] for d in ds}
    assert len(ds)==len(actual)==5 and names<=actual,actual
    assert {n.rsplit('.',1)[1] for n in actual-names}==private
    assert all(re.fullmatch(r'_private\.ImbalancedChen\.P3BTargetScale\.\d+\.ImbalancedChen\.P3BTargetScale\.\w+',n) for n in actual-names)
    assert len(inv)==1 and inv[0]['module']==targets[0]
    assert actual==set(inv[0]['serialized_constant_names'])==set(inv[0]['environment_constant_names'])
    assert all(d['module']==targets[0] and not any(d[k] for k in ('is_unsafe','is_partial','is_axiom')) and set(d['axioms'])<={'Classical.choice','Quot.sound','propext'} and all(d[k].strip() and '⋯' not in d[k] for k in ('type','readable_type')) for d in ds)
    replay=[s.removeprefix('replaying ') for s in (logs/'batch-checker.log').read_text().splitlines() if s.startswith('replaying ')]
    assert replay==targets
    (logs/'SCALE_DIAGNOSTIC.json').write_text(json.dumps(dict(status='PASS_LINEAR_TARGET_SCALE_ONLY',source_commit=ref,replay_targets=targets,owned_names=sorted(actual),whole_p3b_accepted=False),indent=2))
else:raise SystemExit('unexpected mode')
