"""Readonly bridge for the sealed, independently reviewed ShapeArrays B1 parent."""
import hashlib
import json
import math
from pathlib import Path
import re
from generic_common import (IntegrityError, Reader, ReadOnlyGuard, canonical_path, exact_tree,
                            map_summary, pin_file, require, require_map, unique, valid_pin)

B1 = Path('/workspace/p26-cell06-shapearrays-b1-controller-20261128')
R2_ROOT = Path('/workspace/p26-cell06-family-revision4-r2-20261128')
ROOT = Path(__file__).resolve().parent
INPUT = dict(path='/workspace/p26-cell06-generic-root-execution-20261128/INPUT_CONTRACT_001.json',bytes=2449,
             sha256='fd8e2af8e51ed87fd7caf197d20510980631f10b91c19da44998ae51629fb539')
B1_LOCK = dict(path=str(B1/'SOURCE_LOCK.json'),bytes=3737,sha256='4a3457b38743c7cc2b067a75a3670172208487e372f1cb4c0e40c20810b48109')
R2_LOCK = dict(path=str(R2_ROOT/'SOURCE_LOCK.json'),bytes=2471,sha256='ef736daf3aaaeadb8164ca9d5608fcad833cbcfc55c63a5d6a48375ad487f24d')
FIXED = {'b1_source_lock':B1_LOCK['sha256'],'b1_delivery':'2dd982733389f16b5346be787a2a0c28e8d2045c01d6376adb58fe8b5caf2ece',
         'graph':'ecd1c7e2156e69acd099b7e08f9b47f448c8ac2bf75d7f531a3cb7785e99895b',
         'revision_report':'5e35bff706a07088d74de583d642beb6b9041d06ca38b8d00a7fe0646a9ee6a8',
         'qualified1642_input_contract':'eb53c0e88da8c88337a32654c5c1a7ba086430c5ccb689b0aea46ec6fb1b8336',
         'b1_actual_review':'ab32d2e54bfadbb05eea5b6e382cd4355240e85f9f0c8de2b7fd444f1637f44b'}
FIELDS = set(FIXED) | {'b1_context','b1_seal','b1_family','b1_batch','schema','status'}
PROTOCOL='source_revision4_shape_family_batch_global_boundary_v1'
CERT_SCHEMA='cell06_generic_readonly_b1_parent_certificate_v1'
GENERIC_PROTOCOL='cell06_generic_same_graph_batch_global_boundary_v1'
SHAPE='ImbalancedChen.P2OriginalSaving19Geometry06ScalableShapeArrays'
ROWS='ImbalancedChen.P2OriginalSaving19Geometry06ScalableRowsNode000To014'
MINIMA='ImbalancedChen.P2OriginalSaving19Geometry06ScalableAllOriginalConstraintMinimaBlock006'
OLD={'ImbalancedChen.P2OriginalSaving19ArchiveGeometryData06','ImbalancedChen.P2OriginalSaving19ArchiveMomentData06'}
MODES=['normal','stock-leanchecker','full-owned']
RECEIPTS=('marker','command','result','process_return','local_inputs','log')
FLAGS=['--trust=0','-DwarningAsError=true','-j1','-M12288','-DmaxRecDepth=1000000','-DmaxHeartbeats=0']
FALSE_FLAGS=('original_full_snapshot_verified','Cell06_integral_complete','P2_6_complete')


def validate_input_contract(value:dict)->dict:
    require(type(value) is dict and set(value)==FIELDS and value['schema']=='cell06_generic_b1_authority_contract_v1'
            and value['status']=='REAL_REVIEWED_B1_1643_AUTHORITY','Real B1 generic authority required')
    for name in FIELDS-{'schema','status'}:
        valid_pin(value[name])
        require(value[name]['sha256']!='0'*64 and value[name]['bytes']>0,'Empty input authority')
    require(all(value[name]['sha256']==sha for name,sha in FIXED.items()),'Wrong fixed input authority')
    return value


def same_bytes(a,b):
    return all(valid_pin(a)[k]==valid_pin(b)[k] for k in ('bytes','sha256'))


def pin_refs(value):
    if isinstance(value,dict):
        if set(value)=={'path','bytes','sha256'}:
            yield valid_pin(value)
        else:
            for child in value.values():
                yield from pin_refs(child)
    elif isinstance(value,list):
        for child in value:
            yield from pin_refs(child)


def copy_index(rows):
    by={}
    for row in rows:
        logical,physical=row['logical'],row['physical']
        require(row['original_identity_preserved'] is True and row['independent_inode'] is True
                and same_bytes(logical,physical) and logical['path']!=physical['path'],'Invalid transport link')
        require(physical['path'] not in by,'Duplicate transport link')
        by[physical['path']]=row
    return by


def original_ref(item,rows):
    by=copy_index(rows)
    seen=set()
    while item['path'] in by:
        require(item['path'] not in seen,'Transport cycle')
        seen.add(item['path'])
        row=by[item['path']]
        require(row['physical']==item,'Transport digest change')
        item=row['logical']
    return item


def barrier_union(base,catalog,records):
    by={row['module']:row for row in base}
    require(len(base)==len(by) and set(by)==set(catalog) and SHAPE not in by,'Incomplete base barriers')
    require({n for n,r in by.items() if r.get('old_data_forbidden')}==OLD,'Wrong oldData barriers')
    for owner,row in by.items():
        require(row['forbidden_modes']==MODES,'Inherited mode repetition')
        status='original_pending_three_modes_forbidden' if owner==ROWS else 'accepted_membership_forbidden'
        require(row['status']==status,'Membership provenance rewritten')
    for owner,group in ((ROWS,by[ROWS]['original_mode_records']),(SHAPE,records)):
        require([r['mode'] for r in group]==MODES and all(r['owner']==owner for r in group),'Wrong original three-mode evidence')
    return [*base,dict(module=SHAPE,status='original_B1_three_modes_forbidden',forbidden_modes=list(MODES),
                       original_mode_records=records,permanent_normal=records[0]['object'])]


def review_header(qa,a,family):
    require(qa['schema']=='p26_b1_actual_run_independent_acceptance_review_v1' and qa['status']=='ACCEPTED_B1_CONTEXT_1643',
            'Wrong actual B1 review schema/status')
    counts=qa['counts']
    require(type(counts) is dict and set(counts)=={'Critical','Important','Minor'} and all(type(n) is int and n==0 for n in counts.values()),
            'Actual B1 review findings')
    require(all(qa[k] is True for k in ('formal_acceptance','B1_formal_acceptance_verified','new_context_usable_as_accepted_parent'))
            and all(qa[k] is False for k in FALSE_FLAGS),'Wrong review scope')
    require(all(qa[k]==a['b1_'+k] for k in ('family','batch','context','seal')) and qa['accepted_parent']==family['base_context'],
            'Actual review belongs to a different lineage')


def validate_context(a,f,b,seal,ctx,records,canonical):
    require(b['owners']==[SHAPE] and b['family']==a['b1_family'] and b['parent_context']==f['base_context'],
            'Wrong epoch lineage')
    require(seal['protocol']==PROTOCOL and seal['status']=='BATCH_ACCEPTED' and seal['formal_acceptance'] is True
            and seal['P2_6_complete'] is False and seal['global_validation_scope']=='batch_boundary' and seal['owners']==[SHAPE]
            and seal['family']==a['b1_family'] and seal['batch']==a['b1_batch'] and seal['parent_context']==b['parent_context']
            and seal['pending_mode_receipts']==[r['marker'] for r in records], 'Seal/receipt transplant')
    require([r['mode'] for r in records]==MODES and all(r['owner']==SHAPE for r in records)
            and SHAPE not in f['base_catalog'] and same_bytes(canonical,records[0]['object']) and canonical!=records[0]['object'],
            'Invalid Shape original object/records')
    catalog={**f['base_catalog'], SHAPE:dict(source=f['project_sources'][SHAPE],selected_object=canonical,
                                             normal_success_artifact=records[0]['object'],origin='new_shape_B1_original_successful_modes')}
    expected=dict(schema='shape_b1_accepted1643_context_v1',protocol=PROTOCOL,family=a['b1_family'],batch=a['b1_batch'],
                  batch_seal=a['b1_seal'],accepted_parent=b['parent_context'],project_closure=catalog,native_artifacts=f['native_artifacts'],
                  runtime=f['runtime'],lean_path=f['lean_path'],qualified_parent=f['certificate'],accepted_new_modules=[SHAPE],
                  formal_acceptance=True,**dict.fromkeys(FALSE_FLAGS,False))
    require(ctx==expected and ctx['formal_acceptance'] is True and all(ctx[k] is False for k in FALSE_FLAGS),'B1 accepted context reconstruction failed')
    return catalog


def selector_union(spec,baseline,fp,bp,selector,baseline_pin,parent,static):
    require(spec==dict(protocol=PROTOCOL,family=fp,parent_context=parent,baseline=baseline_pin,prefix_inputs=[parent],
                       batch_static=static) and type(baseline) is list,'B1 G selector domain mismatch')
    return unique(baseline+[parent,*static,selector,baseline_pin,fp,bp])


def actual_env(stage,f):
    sysroot=f['environment']['sysroot']
    return dict(HOME=str(stage/'home'),TMPDIR=str(stage/'tmp'),LANG='C.UTF-8',LC_ALL='C.UTF-8',TZ='UTC',
                LEAN_PATH=f['lean_path'],LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',LEAN_SYSROOT=sysroot,PATH=sysroot+'/bin:/usr/bin:/bin')


def env_hash(env):
    return hashlib.sha256(json.dumps(env,sort_keys=True,separators=(',',':')).encode()).hexdigest()


def module_path(root,folder,owner,suffix):
    require(re.fullmatch(r'ImbalancedChen(?:\.[a-zA-Z0-9_]+)+',owner),'Invalid project module')
    return root/folder/Path(owner.replace('.','/')).with_suffix(suffix)


def process_metrics(obj):
    names=('exit_code','seconds','stop_reason','sampled_peak_tree_rss_bytes')
    out={k:obj[k] for k in names}
    require(type(out['exit_code']) is int and out['exit_code']==0 and out['stop_reason'] is None
            and type(out['seconds']) in (int,float) and math.isfinite(out['seconds']) and out['seconds']>=0
            and type(out['sampled_peak_tree_rss_bytes']) is int and out['sampled_peak_tree_rss_bytes']>=0,'Invalid process return')
    return out


def verify_triple(reader,loader,a,f,b,s,qa,stage,canonical):
    source=f['project_sources'][SHAPE]
    helper=b['helpers'][0]
    family=Path(f['family_root'])
    require(helper['path']==str(stage/'helpers'/(SHAPE+'.Owned.lean')) and b['helpers']==[helper]
            and source['path']==str(module_path(family,'project',SHAPE,'.lean')),'Wrong Shape source/helper path')
    env=actual_env(stage,f)
    require(qa['Lean_environment']==env and qa['Lean_environment_sha256']==b['environment_sha256']==env_hash(env),'Mode environment differs')
    argv=[[f['runtime']['lean']['path'],*FLAGS,'-o','__NORMAL_OUTPUT__',source['path']],
          [f['runtime']['leanchecker']['path'],'--verbose',SHAPE],[f['runtime']['lean']['path'],*FLAGS,helper['path']]]
    common=[source,helper,*f['code_pins'],*f['runtime'].values(),*f['authority_D_anchors']]
    delta=[]
    records=[]
    require(len(s['pending_mode_receipts'])==len(qa['modes'])==3,'Wrong B1 triple')
    for mode,args,mp,row in zip(MODES,argv,s['pending_mode_receipts'],qa['modes'],strict=True):
        attempt=canonical_path(mp['path']).parent
        require(attempt.parent==stage/'steps'/SHAPE/mode and re.fullmatch(r'[0-9]+-[a-f0-9]{8}',attempt.name)
                and mp['path']==str(attempt/'PENDING.json') and row['attempt']==attempt.name and row['mode']==mode,'Wrong original attempt')
        ident=dict(protocol=PROTOCOL,family=a['b1_family'],batch=a['b1_batch'],key=SHAPE,mode=mode,global_validation_scope='batch_boundary',
                   batch_pre=s['global_pre'],environment_sha256=b['environment_sha256'],argv=args,cwd=str(family/'project'),timeout=2400,rss_bytes=12*1024**3)
        marker=reader.read(mp)
        rp=marker['result']
        result=reader.read(rp)
        retp=result['process_return']
        ret=reader.read(retp)
        cp=result['command']
        command=reader.read(cp)
        lp=command['local_inputs']
        log=result['log']
        sidefiles={'RESULT.json':rp,'PROCESS_RETURN.json':retp,'COMMAND.json':cp,'LOCAL_INPUTS.json':lp,'output.log':log}
        require(all(item['path']==str(attempt/name) for name,item in sidefiles.items()),'Foreign receipt sidefile')
        actual=[str(attempt/'normal.olean') if x=='__NORMAL_OUTPUT__' else x for x in args]
        require(command['identity']==row['identity']==ident and command['actual_argv']==row['actual_argv']==actual
                and command['started_unix_ns']==row['started_unix_ns'],'Mode identity or actual argv differs')
        local=reader.read(lp)
        expected=unique(common)
        require(local==expected and type(local) is list,'Local D selector differs')
        summary=map_summary(local)
        require(all(row[k]==summary[v] for k,v in [('local_D_bytes','bytes'),('local_D_count','files'),('local_D_pin_map_digest','map_sha256')]),
                'Reviewed local D differs')
        metrics=process_metrics(result)
        require(metrics==ret['process_result']==process_metrics(row) and process_metrics(ret['process_result'])==metrics
                and ret['protocol']==PROTOCOL and ret['identity']==ident and ret['command']==cp and ret['log']==log
                and ret['object']==result['object'] and ret['formal_acceptance'] is False and ret['status']=='PROCESS_RETURNED_PENDING_LOCAL_AND_GLOBAL_CHECKS',
                'Invalid original PROCESS_RETURN chain')
        require(result['mode_validation_error'] is None and row['mode_validation_error'] is None and result['formal_acceptance'] is False
                and result['protocol']==PROTOCOL and result['global_validation_scope']=='batch_boundary' and 'postcheck' not in result
                and result['local_post']==dict(inputs=lp,all_local_files_matched=True,file_count=len(local)) and row['timings']==result['timings'],
                'Invalid original RESULT local/global status')
        obj=result['object']
        text=reader.raw(log).decode()
        require('sorryAx' not in text,'Disallowed proof output')
        if mode=='normal':
            require(obj['path']==str(attempt/'normal.olean') and same_bytes(obj,canonical) and canonical!=obj,'Invalid permanent normal artifact')
            require(not Path(obj['path']).samefile(canonical['path']),'Canonical artifact hard-linked')
            parsed=loader.load('controller').normal_validator(text,result)
        elif mode=='stock-leanchecker':
            require(obj is None and 'replaying '+SHAPE in text,'Wrong official replay output')
            parsed={'stock_leanchecker_exit_zero':True}
        else:
            require(obj is None,'Owned audit produced a new object')
            parsed=loader.load('evidence').validate_audit(text,[SHAPE],set(f['base_catalog'])|{SHAPE},f['external_modules'])
            verify_owned_summary(parsed,qa['owned_audit'],len(f['base_catalog'])+1,len(f['external_modules']))
        status='NORMAL_SUCCEEDED_PENDING_GLOBAL' if mode=='normal' else 'PROCESS_VALIDATED_PENDING_GLOBAL'
        require(marker==dict(protocol=PROTOCOL,status=status,identity=ident,result=rp,process_return=retp,validated=parsed,
                             formal_acceptance=False,batch_post=None,P2_6_complete=False),'Pending marker differs')
        record=dict(owner=SHAPE,mode=mode,marker=mp,result=rp,command=cp,log=log,local_inputs=lp,process_return=retp,object=obj,validated=parsed)
        require(all(record[k]==row[k] for k in (*RECEIPTS,'object')),'QA mode receipt transplant')
        side=[record[k] for k in RECEIPTS]
        if obj:
            side.append(obj)
            common.append(canonical)
        common.extend(side)
        delta.extend(local+side)
        records.append(record)
    return records,unique(delta)


def verify_owned_summary(parsed,qa,project_count,external_count):
    require(qa['imports']==project_count+external_count and qa['project_imports']==project_count
            and qa['external_imports']==external_count,'Reviewed import counts differ')
    decls=parsed['canonical'].get(SHAPE,[])
    shared=parsed['shared'].get(SHAPE,[])
    require(qa['inventory']==parsed['inventories'][SHAPE] and qa['canonical_count']==len(decls)
            and qa['shared_occurrences']==len(shared) and qa['target_modules']==1
            and qa['complete']==dict(module=SHAPE,count=len(decls),shared_count=len(shared),serialized_count=len(decls)+len(shared)),
            'Reviewed owned inventory differs')
    index=[dict(name=d['name'],type_characters=len(d['type']),type_sha256=hashlib.sha256(d['type'].encode()).hexdigest(),
                **{k:d[k] for k in ('axioms','unsafe','partial','axiom')}) for d in decls]
    require(sorted(index,key=lambda x:x['name'])==sorted(qa['declaration_type_index'],key=lambda x:x['name'])
            and qa['type_total_characters']==sum(d['type_characters'] for d in index)
            and qa['type_max_characters']==max((d['type_characters'] for d in index),default=0),'Reviewed type index differs')

def verify_failed(reader,row,owner):
    require(row['module']==owner and type(row['exit_code']) is int and row['exit_code']==1
            and row['stop_reason'] is None and row['object'] is None,'Wrong original failed tuple')
    command=reader.read(row['command'])
    were=reader.read(row['process_return'])
    result=reader.read(row['result'])
    directory=canonical_path(row['command']['path']).parent
    names={'command':'COMMAND.json','local_inputs':'LOCAL_INPUTS.json','process_return':'PROCESS_RETURN.json','result':'RESULT.json','log':'output.log'}
    require(all(row[k]['path']==str(directory/name) for k,name in names.items()) and directory.parent.name=='normal'
            and directory.parent.parent.name==owner,'Original failed attempt transplanted')
    exact_tree(directory,[row[k]['path'] for k in names])
    ident=command['identity']
    require(ident==row['old_identity'] and ident['key']==owner and ident['mode']=='normal' and ident['family']==row['old_family']
            and ident['batch']==row['old_batch'] and ident['argv'][-1]==row['old_source']['path']
            and command['actual_argv']==[str(directory/'normal.olean') if x=='__NORMAL_OUTPUT__' else x for x in ident['argv']]
            and command['local_inputs']==row['local_inputs'] and were['identity']==ident
            and result['command']==were['command']==row['command'] and result['log']==were['log']==row['log']
            and result['process_return']==row['process_return'] and result['object'] is were['object'] is None
            and type(result['exit_code']) is int and result['exit_code']==1 and result['stop_reason'] is None
            and all(result[k]==v for k,v in were['process_result'].items()),'Failed outcome chain differs')
    reader.check(row['log'])
    for item in reader.read(row['local_inputs']):
        reader.check(item)


def qualified_lineage(r,loader,a,f,graph):
    parent=loader.load('shape_parent')
    authority=parent.validate_authority_contract(r.read(a['qualified1642_input_contract']))
    require(authority['graph']==a['graph'] and authority['revision_report']==a['revision_report']
            and authority['qualifier_source_lock']==R2_LOCK,'Qualified authority graph/lock transplant')
    cert=r.read(f['certificate'])
    require(cert['schema']=='shape_b1_readonly_qualified_prefix_certificate_v1' and cert['authority']==authority
            and cert['input_contract']==a['qualified1642_input_contract'] and cert['controller_source_lock']==a['b1_source_lock']
            and cert['controller_delivery']==a['b1_delivery'] and cert['verified_parent_formal_acceptance'] is True
            and cert['formal_acceptance'] is False,'Wrong B1 parent certificate')
    q=r.read(authority['qualification_context'])
    seal=r.read(authority['qualification_seal'])
    parent.validate_qualified_identity(q,seal,authority)
    review=r.read(authority['qualification_review'])
    require(review['context']==authority['qualification_context'] and review['qualification']==authority['qualification_seal']
            and review['findings']=={'critical':0,'important':0,'minor':0},'Qualified review transplant')
    require(cert['qualified_context']==authority['qualification_context'] and cert['qualified_seal']==authority['qualification_seal']
            and q['new_graph']==cert['graph']==a['graph'] and cert['source_revision_manifest']==a['revision_report']
            and cert['source_mappings']==q['source_mappings'] and q['project_closure']==cert['project_closure']
            and cert['runtime']==q['runtime']==f['runtime'] and cert['native_artifacts']==q['native_artifacts']
            and cert['lean_path']==q['lean_path'] and cert['external_modules']==q['external_modules']==f['external_modules'],
            'Qualified catalog/scope/code bridge mismatch')
    started=r.read(seal['qualification_started'])
    col=r.read(started['collected'])
    post=r.read(seal['D_and_copy_POST'])
    oldfp=col['original_family']
    oldbp=col['original_batch']
    oldf=r.read(oldfp)
    oldb=r.read(oldbp)
    require(seal['original_family']==oldfp and seal['original_unsealed_batch']==oldbp and started['contract']==col['contract']==q['contract']
            and col['accepted_parent']==q['accepted_parent'] and started['source_lock']==col['source_lock']==R2_LOCK
            and cert['environment']==oldf['environment']==f['environment'] and cert['environment_lock']==col['environment_lock']==f['environment_lock']
            and q['lean_path'].split(':')[1:]==f['lean_path'].split(':')[1:]==oldf['lean_path'].split(':')[1:],
            'Qualified original lineage/runtime differs')
    require(oldb['global_inputs']==col['old_global_selector'],'Original selector pin changed')
    old=loader.load('revision4_collect').original_global_items(r,oldf,oldfp,oldb,oldbp)
    require(old==cert['original_physical_G'] and cert['original_global_expected']==col['old_global_expected'],'Original physical G not preserved')
    require_map(old,col['old_global_expected'])
    summary=col['old_global_expected']
    original_pre=r.read(col['old_global_pre'])
    snap=r.read(seal['fresh_original_G_current'])
    require(original_pre['purpose']=='PRE' and original_pre['family']==oldfp and original_pre['batch']==oldbp
            and original_pre['global_inputs']==col['old_global_selector'] and original_pre['files_checked']==summary['files']
            and original_pre['actual_map_sha256']==summary['map_sha256'] and original_pre['bytes_read']==summary['bytes']
            and original_pre['matched'] is True and original_pre['mismatches']==[],'Original PRE differs')
    require(snap['identity']==dict(contract=q['contract'],old_family=oldfp,old_batch=oldbp,old_pre=col['old_global_pre'],original_selector=oldb['global_inputs'])
            and snap['expected']==summary and snap['files_attempted']==snap['files_hashed']==summary['files']
            and snap['actual_map_sha256']==summary['map_sha256'] and snap['bytes_read']==summary['bytes']
            and snap['matched'] is True and snap['mismatches']==[] and snap['old_POST_created'] is False,'Qualified old G report differs')
    qinputs=r.read(post['qualifier_inputs'])
    dpre=r.read(seal['D_PRE'])
    pending=col['pending']
    require(cert['qualification_input_pins']==qinputs['pins'] and qinputs['contract']==q['contract']==dpre['contract']==post['contract']
            and dpre['pins']==unique(pending['actual_local_pins']) and dpre['actual_matched'] is True and post['actual_D_matched'] is True
            and post['metadata_input_post_matched'] is True and post['copy_readback']['source_and_copy_actual_bytes_matched'] is True
            and cert['original_pending_local_D']==pending['actual_local_pins'] and cert['original_epoch_pins']==pending['exact_epoch_pins'],
            'Qualified controls/D/epoch scope differs')
    copies=r.read(seal['copy_map'])
    metadata=[started['collected'],seal['qualification_started'],seal['D_PRE'],seal['copy_map'],seal['fresh_original_G_current'],
              post['qualifier_inputs'],seal['D_and_copy_POST'],seal['all_mode_barriers'],seal['exact_failed_release']]
    outputs=r.read(authority['qualification_outputs_post'])
    parent.validate_output_closure(outputs,metadata,copies)
    expected_q=unique(metadata+outputs['physical_copies']+[authority[k] for k in ('qualification_outputs_post','qualification_seal','qualification_context')])
    require(cert['qualified_files']==expected_q and cert['copy_map']==copies and cert['qualified_stage']==str(Path(authority['qualification_context']['path']).parent),
            'Qualified provider files/copy map differ')
    exact_tree(cert['qualified_stage'],[x['path'] for x in expected_q],('home','tmp'))
    ledgers=r.read(seal['all_mode_barriers'])
    require(q['all_mode_barriers']==seal['all_mode_barriers'] and ledgers==cert['all_mode_barriers']==f['all_mode_barriers']
            and ledgers==col['membership_barriers']+[pending['pending_barrier']] and seal['original_mode_records']==pending['records']
            and q['project_closure'][ROWS]['original_mode_records']==pending['records'],'Rows provenance changed')
    for rec in pending['records']:
        ident=r.read(rec['command'])['identity']
        require(ident['family']==oldfp and ident['batch']==oldbp and ident['key']==ROWS and ident['mode']==rec['mode'],'Original Rows receipt identity changed')
    shape_failure=r.read(seal['exact_failed_release'])
    require(cert['failed_releases']==f['failed_releases']==[shape_failure] and col['failed_release']==shape_failure
            and q['failed_release']==seal['exact_failed_release'],'Shape failure evidence differs')
    minima=r.read(oldf['failed_releases_manifest'])
    require(minima==oldf['failed_releases'] and len(minima)==1,'Missing historical Minima tuple')
    for row,owner in ((shape_failure,SHAPE),(minima[0],MINIMA)):
        verify_failed(r,row,owner)
    loader.load('revision4_collect').validate_revision(r,r.read(shape_failure['old_graph']),graph,r.read(a['revision_report']))
    roots=oldf['normal_search_roots']+[str(Path(oldfp['path']).parent/'batches')]
    require(roots==cert['normal_search_roots'] and f['normal_search_roots']==roots+[cert['qualified_stage']],'Historical search roots changed')
    return cert, [minima[0],shape_failure]


def verify_snapshot(r,a,b,s,qa,purpose,summary,stage):
    key='global_'+purpose.lower()
    item=s[key]
    path=canonical_path(item['path'])
    report=r.read(item)
    require(path.parent==stage/'state' and re.fullmatch(purpose+r'-[0-9]+\.json',path.name)
            and qa[key]==dict(pin=item,report=report) and report['protocol']==PROTOCOL and report['purpose']==purpose
            and report['global_validation_scope']=='batch_boundary' and report['family']==a['b1_family'] and report['batch']==a['b1_batch']
            and report['global_inputs']==b['global_inputs'] and report['matched'] is True and report['mismatches']==[]
            and report['formal_acceptance'] is False and report['files_checked']==summary['files'] and report['bytes_read']==summary['bytes']
            and report['actual_map_sha256']==summary['map_sha256'],'Invalid independently reconstructed '+purpose)


def verify_transport(r,f,cert,family,graph):
    transport=r.read(f['transport'])
    require(transport['rows']==f['copy_map'] and transport['qualified_context']==cert['qualified_context']
            and transport['original_identities_unchanged'] is True and transport['formal_acceptance'] is False,'B1 transport changed')
    copied=copy_index(transport['rows'])
    for row in transport['rows']+cert['copy_map']:
        require(not Path(row['logical']['path']).samefile(row['physical']['path']),'Transport hard link')
    base=r.read(f['base_context'])
    require(base['project_closure']==f['base_catalog'] and base['certificate']==f['certificate'] and base['qualified_context']==cert['qualified_context']
            and base['verified_parent_formal_acceptance'] is True and base['formal_acceptance'] is False
            and base['runtime']==f['runtime'] and base['native_artifacts']==f['native_artifacts']
            and set(f['base_catalog'])==set(cert['project_closure']) and SHAPE not in f['base_catalog'],'Wrong copied base')
    def check_copy(logical,physical):
        row=copied[physical['path']]
        require(row['logical']==logical and row['physical']==physical,'Transport source identity substituted')
    for name,entry in cert['project_closure'].items():
        target=f['base_catalog'][name]
        for key,folder,suffix in [('source','project','.lean'),('selected_object','objects','.olean')]:
            require(target[key]['path']==str(module_path(family,folder,name,suffix)),'Catalog path mismatch')
            check_copy(entry[key],target[key])
        check_copy(entry['selected_object'],f['restore_parent_objects'][name])
        require(target=={**entry,'source':target['source'],'selected_object':target['selected_object'],'original_accepted_entry':entry},
                'Original accepted catalog lineage changed')
    require(set(f['project_sources'])==set(f['base_catalog'])|set(graph['entries'])
            and set(f['project_files'])=={x['path'] for x in f['project_sources'].values()},'Project source domain differs')
    for name,source in f['project_sources'].items():
        if name in f['base_catalog']:
            require(source==f['base_catalog'][name]['source'],'Original source transplant')
        else:
            check_copy(graph['entries'][name]['source'],source)
    for logical,physical in zip(cert['native_artifacts'],f['native_artifacts'],strict=True):
        check_copy(logical,physical)
    for logical,physical in zip(cert['raw_inputs'],f['raw_copies'],strict=True):
        check_copy(logical,physical)


QUALIFIED_DOMAINS=('original_physical_G','qualified_files','qualification_input_pins','original_pending_local_D',
                   'original_epoch_pins','authority_D_anchors','observed_metadata_pins')
G_DOMAINS=('original_physical_G','b1_physical_G','qualified_files','qualification_input_pins','original_pending_local_D',
           'original_epoch_pins','qualified_observed_metadata','evidence_pins','authority_D_anchors','catalog_pins')


def expand_parent_G(certificate:dict)->list[dict]:
    require(certificate.get('schema')==CERT_SCHEMA and certificate.get('protocol')==GENERIC_PROTOCOL,
            'Wrong generic parent certificate schema/protocol')
    for key,summary in [('original_physical_G','original_global_expected'),('b1_physical_G','b1_global_expected')]:
        require_map(certificate[key],certificate[summary])
    rows=unique(x for domain in G_DOMAINS for x in certificate[domain])
    require_map(rows,certificate['parent_global_expected'])
    return rows


# Independent reference for the original collector's metadata observation set.
# The retained derive-evidence.py accounts for these paths from original pinned
# control manifests without opening the described physical payloads.
EVIDENCE_EXPECTED=dict(files=240,bytes=221416241,
                       map_sha256='e259fa5293d322b1f8aae96c5178ec28c11493614f134e89627ba21131edadfd')
HISTORY_SHA='7fd37fde54e63faf137b537f107ca82e3f01fbb1422ff2bd9cb4d89947bfc8e8'


def _same_domain(actual,expected,label):
    from generic_common import _require_same_certificate
    try:
        _require_same_certificate(actual,expected)
    except IntegrityError as exc:
        raise IntegrityError(label+' differs from independently anchored metadata') from exc


def _nonnegative_time(value):
    return type(value) is float and math.isfinite(value) and value>=0


def _reviewed_certificate(r,cert,a):
    """Read pinned control JSON only. No mode replay, selector payload scan or fresh collector."""
    old,b,ctx,seal,qa=(r.read(a[k]) for k in ('b1_family','b1_batch','b1_context','b1_seal','b1_actual_review'))
    review_header(qa,a,old)
    records=[]
    require(len(qa['modes'])==len(seal['pending_mode_receipts'])==3,'Incomplete reviewed Shape receipts')
    for mode,row,mp in zip(MODES,qa['modes'],seal['pending_mode_receipts'],strict=True):
        require(row['mode']==mode and row['marker']==mp,'Reviewed Shape receipt identity differs')
        records.append(dict(owner=SHAPE,mode=mode,**{k:row[k] for k in (*RECEIPTS,'object')},
                            validated=r.read(mp)['validated']))
    catalog=validate_context(a,old,b,seal,ctx,records,qa['canonical_object'])
    barriers=barrier_union(old['all_mode_barriers'],old['base_catalog'],records)
    q=r.read(old['certificate'])
    old_family=canonical_path(old['family_root'])
    baseline=r.read(old['base_global_inputs'])
    g=selector_union(r.read(b['global_inputs']),baseline,a['b1_family'],a['b1_batch'],b['global_inputs'],
                     old['base_global_inputs'],b['parent_context'],b['helpers']+[b['whitelist'],old['cold_readback']])
    require(qa['G_selector']==b['global_inputs'] and qa['actual_global_maps_equal'] is True,'Wrong reviewed B1 selector')
    require_map(g,qa['G_expected_metadata'])
    graph=r.read(a['graph'])
    mapping=dict(module=SHAPE,graph_logical_source=graph['entries'][SHAPE]['source'],
                 compiled_physical_source=old['project_sources'][SHAPE],same_original_bytes=True,identities_interchanged=False)
    catalog_pins=unique([*pin_refs(catalog),*pin_refs(old['copy_map']),*pin_refs(q['copy_map']),*old['project_sources'].values(),
                         *old['native_artifacts'],*old['runtime'].values(),*old['raw_copies'],old['environment_lock']])
    evidence=cert['evidence_pins']
    require_map(evidence,EVIDENCE_EXPECTED)
    _same_domain(evidence,unique(evidence),'Observed evidence path order/uniqueness')
    failures=cert['historical_failed_evidence']
    history_bytes=json.dumps(failures,sort_keys=True,ensure_ascii=False,allow_nan=False,separators=(',',':')).encode()
    require(hashlib.sha256(history_bytes).hexdigest()==HISTORY_SHA,'Wrong historical failure provenance')
    expected=dict(schema=CERT_SCHEMA,protocol=GENERIC_PROTOCOL,input_contract=INPUT,authority=a,
                  accepted_context=a['b1_context'],accepted_seal=a['b1_seal'],accepted_parent=ctx['accepted_parent'],
                  qualified_parent=ctx['qualified_parent'],project_closure=catalog,graph=a['graph'],revision_report=a['revision_report'],
                  copy_map=q['copy_map']+old['copy_map'],source_mappings=q['source_mappings']+[mapping],raw_inputs=old['raw_copies'],
                  b1_physical_G=g,b1_global_expected=map_summary(g),qualified_observed_metadata=q['observed_metadata_pins'],
                  catalog_pins=catalog_pins,evidence_pins=evidence,
                  authority_D_anchors=unique([*old['authority_D_anchors'],*pin_refs(a),INPUT,a['b1_seal'],a['b1_context']]),
                  original_B1_mode_records=records,all_mode_barriers=barriers,historical_failed_evidence=failures,
                  active_failed_releases=[],normal_search_roots=sorted(set(old['normal_search_roots']+
                      [str(old_family.parents[1]),str(old_family/'batches')])),verified_parent_formal_acceptance=True,
                  formal_acceptance=False,executor_calls=0,Lean_commands=0,**dict.fromkeys(FALSE_FLAGS,False))
    for k in ('project_sources','native_artifacts','runtime','environment','environment_lock','lean_path','external_modules'):
        expected[k]=old[k]
    for k in ('original_physical_G','original_global_expected','qualified_files','qualification_input_pins',
              'original_pending_local_D','original_epoch_pins'):
        expected[k]=q[k]
    expected['parent_global_expected']=map_summary(x for k in G_DOMAINS for x in expected[k])
    _same_domain(cert,expected,'Complete predecessor certificate projection')


def verify_family_authority(f):
    """Verify the post-seed projection from independently anchored predecessor metadata."""
    from generic_common import baseline_union, plan_seed
    family=canonical_path(f['family_root'])
    require(family==ROOT/'families/main','Unexpected fixed family namespace')
    audit=f.get('certificate_revalidation')
    keys={'source_certificate','input_contract','collector_calls','executor_calls','reconstruction_and_comparison_seconds',
          'max_process_rss_kib_before','max_process_rss_kib_after','input_block_operations'}
    require(type(audit) is dict and set(audit)==keys and valid_pin(audit['source_certificate'])==f['certificate']
            and valid_pin(audit['input_contract'])==INPUT and type(audit['collector_calls']) is int and audit['collector_calls']==1
            and type(audit['executor_calls']) is int and audit['executor_calls']==0
            and _nonnegative_time(audit['reconstruction_and_comparison_seconds'])
            and all(type(audit[k]) is int and audit[k]>=0 for k in ('max_process_rss_kib_before','max_process_rss_kib_after','input_block_operations'))
            and audit['max_process_rss_kib_after']>=audit['max_process_rss_kib_before'],'Missing or mistyped first-seed certificate verification')
    cp=valid_pin(f['certificate'])
    path=canonical_path(cp['path'])
    require(path.parent==ROOT/'certificates' and path.suffix=='.json','Unexpected collected certificate namespace')
    r=Reader()
    a=validate_input_contract(r.read(INPUT))
    cert=r.read_certificate(cp)
    _reviewed_certificate(r,cert,a)
    # The same metadata-only deterministic mapping used by the exclusive cold seed.
    layout=plan_seed(cert,family)
    copies=[dict(row,original_identity_preserved=True,independent_inode=True) for row in layout['copies']]
    scope=dict(protocol=GENERIC_PROTOCOL,formal_acceptance=False,**dict.fromkeys(FALSE_FLAGS,False))
    lineage=dict(certificate=cp,accepted_context=a['b1_context'],accepted_seal=a['b1_seal'],
                 original_accepted_parent=cert['accepted_parent'],qualified_parent=cert['qualified_parent'])
    pins={}
    for key,name in (('base_context','BASE_CONTEXT'),('transport','TRANSPORT'),('all_mode_barriers_manifest','ALL_MODE_BARRIERS'),
                     ('historical_failed_evidence_manifest','HISTORICAL_FAILED_EVIDENCE'),('base_global_inputs','BASE_GLOBAL_INPUTS'),
                     ('cold_readback','COLD_READBACK')):
        pins[key]=valid_pin(f[key])
        require(pins[key]['path']==str(family/(name+'.json')),'Foreign seed manifest '+key)
    early=[pins[k] for k in ('base_context','transport','all_mode_barriers_manifest','historical_failed_evidence_manifest')]
    # The dispatcher already bound code_pins to the authenticated static delivery.
    controls=f['code_pins']
    expected_family=dict(schema='cell06_generic_independent_family_v1',family_root=str(family),**scope,**lineage,**pins,
                         project_files=sorted(x['path'] for x in layout['project_sources'].values()),copy_map=copies,
                         code_pins=controls,certificate_revalidation=audit,source_revision_manifest=a['revision_report'],
                         authority_D_anchors=unique([*cert['authority_D_anchors'],cp,*early]),maximum_batch_size=8,
                         concurrency=1,rss_gib=12,wall_seconds=2400,outer_limits=dict(memory_mb=13107,timeout_seconds=3600,cpu_threads=1))
    for k in ('base_catalog','project_sources','native_artifacts','restore_parent_objects','raw_copies','lean_path'):
        expected_family[k]=layout[k]
    for k in ('runtime','environment','environment_lock','external_modules','source_mappings','graph','all_mode_barriers',
              'historical_failed_evidence','active_failed_releases','normal_search_roots'):
        expected_family[k]=cert[k]
    _same_domain({k:v for k,v in f.items() if k not in ('_anchor','_invocation_deadline')},expected_family,'Complete cold FAMILY projection')
    base=dict(schema='cell06_generic_copied1643_base_v1',**scope,**lineage,verified_parent_formal_acceptance=True,
              project_closure=layout['base_catalog'],native_artifacts=layout['native_artifacts'],lean_path=layout['lean_path'],
              **{k:cert[k] for k in ('runtime','environment','environment_lock','external_modules')})
    _same_domain(r.read(pins['base_context']),base,'Copied base context')
    _same_domain(r.read(pins['transport']),dict(schema='cell06_generic_cold_transport_v1',**scope,**lineage,rows=copies,
                 original_identities_unchanged=True,copy_upper_bytes=layout['copy_upper_bytes']),'Cold transport')
    _same_domain(r.read(pins['all_mode_barriers_manifest']),cert['all_mode_barriers'],'Inherited barrier manifest')
    _same_domain(r.read(pins['historical_failed_evidence_manifest']),cert['historical_failed_evidence'],'Historical failure manifest')
    baseline=baseline_union(cert,copies,[cp,*controls,*early])
    _same_domain(r.read(pins['base_global_inputs']),baseline,'Full baseline G selector')
    cold=r.read(pins['cold_readback'])
    timings={k:cold[k] for k in ('copy_and_metadata_seconds','cold_seconds')}
    require(all(_nonnegative_time(v) for v in timings.values()),'Invalid cold readback timing')
    _same_domain(cold,dict(schema='cell06_generic_cold_baseline_readback_v1',**scope,family_root=str(family),
                 baseline=pins['base_global_inputs'],cold_domain='BASE_GLOBAL_INPUTS entries plus BASE_GLOBAL_INPUTS.json',
                 **map_summary([*baseline,pins['base_global_inputs']]),checked_copy_map=map_summary(x['physical'] for x in copies),
                 actual_matched=True,pre_anchor_namespace_closed=True,copy_upper_bytes=layout['copy_upper_bytes'],**timings),'Cold readback')


def collect_b1_parent(contract_pin:dict,loader)->dict:
    with ReadOnlyGuard():
        require(contract_pin==INPUT,'Collector requires the separately fixed actual input contract')
        r=Reader()
        a=validate_input_contract(r.read(contract_pin))
        lock=r.read(B1_LOCK)
        loader.bind_predecessors(lock,r.read(R2_LOCK))
        for item in [*lock['modules'].values(),lock['controller'],*lock['inputs'],lock['python']]:
            r.check(item)
        body=_collect_verified(r,loader,a,contract_pin,lock)
        return dict(body,schema=CERT_SCHEMA,protocol=GENERIC_PROTOCOL)


def _collect_verified(r,loader,a,contract_pin,lock):
    family=B1/'families/main'
    stage=family/'batches/shapeArraysB1'
    paths={'b1_family':family/'FAMILY.json','b1_batch':stage/'BATCH.json','b1_seal':stage/'state/BATCH_ACCEPTED.json',
           'b1_context':stage/'accepted-contexts'/(SHAPE+'.json')}
    require(all(a[k]['path']==str(p) for k,p in paths.items()),'B1 namespace transplant')
    f=r.read(a['b1_family'])
    b=r.read(a['b1_batch'])
    s=r.read(a['b1_seal'])
    ctx=r.read(a['b1_context'])
    qa=r.read(a['b1_actual_review'])
    review_header(qa,a,f)
    graph=r.read(a['graph'])
    require(f['schema']=='shape_b1_independent_family_v1' and b['schema']=='shape_b1_exact_single_epoch_v1' and f['protocol']==b['protocol']==PROTOCOL
            and f['family_root']==str(family) and b['epoch_index']==1 and b['accepted_before']==[] and b['owners']==f['scope_owners']==[SHAPE]
            and b['concurrency']==f['concurrency']==f['maximum_batch_size']==1 and f['rss_gib']==12 and f['wall_seconds']==2400
            and f['outer_limits']==dict(memory_mb=13107,timeout_seconds=3600,cpu_threads=1) and b['normal_success_recompile_allowed'] is False
            and f['graph']==a['graph'] and f['source_revision_manifest']==a['revision_report'] and f['lean_path'].split(':')[0]==str(family/'objects'),
            'Wrong fixed B1 epoch scope')
    q,failures=qualified_lineage(r,loader,a,f,graph)
    verify_transport(r,f,q,family,graph)
    require(len(f['base_catalog'])==1642 and len(f['native_artifacts'])==555 and len(f['raw_copies'])==2
            and [n for n in graph['topological_order'] if n not in f['base_catalog']][0]==SHAPE,'Wrong qualified base/graph order')
    require(r.read(f['all_mode_barriers_manifest'])==f['all_mode_barriers'] and r.read(f['failed_releases_manifest'])==f['failed_releases'],
            'Mode/control manifest differs')
    delivery=r.read(a['b1_delivery'])
    controls=unique([lock['controller'],a['b1_source_lock'],a['b1_delivery'],lock['python'],*lock['modules'].values(),*lock['inputs'],*delivery['members']])
    require(f['code_pins']==controls,'B1 code control domain differs')
    require(f['authority_D_anchors']==unique(q['authority_D_anchors']+[f[k] for k in ('certificate','base_context','all_mode_barriers_manifest','failed_releases_manifest')]),
            'B1 authority D domain differs')
    require(r.read(b['whitelist'])==[SHAPE] and b['whitelist']['path']==str(stage/'WHITELIST.json')
            and b['global_inputs']['path']==str(stage/'GLOBAL_INPUTS.json'),'B1 frozen selectors differ')
    helper=loader.load('templates').audit(sorted(f['base_catalog'])+[SHAPE],[SHAPE])
    require(r.raw(b['helpers'][0])==helper.encode(),'Owned helper is not original complete locked template')
    baseline=r.read(f['base_global_inputs'])
    frozen=[x['physical'] for x in f['copy_map']]+[f[k] for k in ('base_context','transport','all_mode_barriers_manifest','failed_releases_manifest','certificate')]
    expected=unique([x for k in QUALIFIED_DOMAINS for x in q[k]]+frozen+controls+[a['graph'],a['revision_report']])
    require(baseline==expected,'B1 frozen baseline domain differs')
    cold=r.read(f['cold_readback'])
    cold_expected=map_summary(baseline+[f['base_global_inputs']])
    require(cold['baseline']==f['base_global_inputs'] and cold['family_root']==str(family) and cold['actual_matched'] is True
            and all(cold[k]==v for k,v in cold_expected.items()),'Cold baseline record differs')
    g=selector_union(r.read(b['global_inputs']),baseline,a['b1_family'],a['b1_batch'],b['global_inputs'],f['base_global_inputs'],
                     b['parent_context'],b['helpers']+[b['whitelist'],f['cold_readback']])
    summary=map_summary(g)
    require(qa['G_selector']==b['global_inputs'] and qa['G_expected_metadata']==summary and qa['actual_global_maps_equal'] is True,'QA G domain differs')
    for purpose in ('PRE','POST'):
        verify_snapshot(r,a,b,s,qa,purpose,summary,stage)
    pre_anchor=pin_file(stage/'state/GLOBAL_PRE.json')
    require(r.read(pre_anchor)==dict(snapshot=s['global_pre'],formal_acceptance=False),'B1 GLOBAL_PRE anchor differs')
    canonical=pin_file(module_path(family,'objects',SHAPE,'.olean'))
    records,delta=verify_triple(r,loader,a,f,b,s,qa,stage,canonical)
    catalog=validate_context(a,f,b,s,ctx,records,canonical)
    require(qa['canonical_object']==canonical and qa['normal_success_artifact']==records[0]['object']
            and qa['unique_new_accepted_owner']==SHAPE and qa['accepted_catalog_count']==len(catalog)
            and qa['old_base_catalog_entries_exactly_preserved']==len(f['base_catalog']) and qa['native_count']==len(f['native_artifacts']),
            'QA catalog or normal evidence differs')
    delta=unique(delta+[pre_anchor,s['global_pre'],s['global_post']])
    dsum=map_summary(delta)
    require(delta==s['delta_inputs'] and qa['complete_D_pin_count']==dsum['files'] and qa['complete_D_bytes_independently_checked']==dsum['bytes']
            and qa['complete_D_pin_map_digest']==dsum['map_sha256'] and qa['complete_D_exact_source_selector_reconstruction'] is True,'Complete final D differs')
    for item in delta:
        r.check(item)
    stage_files=[a['b1_batch'],a['b1_context'],a['b1_seal'],b['global_inputs'],b['whitelist'],*b['helpers'],pre_anchor,s['global_pre'],s['global_post']]
    for rec in records:
        stage_files.extend(rec[k] for k in RECEIPTS)
        if rec['object']:
            stage_files.append(rec['object'])
    family_files=[*stage_files,canonical,a['b1_family'],*[row['physical'] for row in f['copy_map']],
                  *[f[k] for k in ('base_context','transport','all_mode_barriers_manifest','failed_releases_manifest','base_global_inputs','cold_readback')]]
    exact_tree(family,[x['path'] for x in family_files],('home','tmp','batches/shapeArraysB1/home','batches/shapeArraysB1/tmp'))
    barriers=barrier_union(f['all_mode_barriers'],f['base_catalog'],records)
    mapping=dict(module=SHAPE,graph_logical_source=graph['entries'][SHAPE]['source'],compiled_physical_source=f['project_sources'][SHAPE],
                 same_original_bytes=True,identities_interchanged=False)
    require(same_bytes(mapping['graph_logical_source'],mapping['compiled_physical_source']),'Wrong logical versus compiled Shape source')
    evidence=unique(stage_files+list(pin_refs(failures))+list(r.expected.values())+list(pin_refs(qa)))
    catalog_pins=unique(list(pin_refs(catalog))+list(pin_refs(f['copy_map']))+list(pin_refs(q['copy_map']))
                        +list(f['project_sources'].values())+f['native_artifacts']+list(f['runtime'].values())+f['raw_copies']+[f['environment_lock']])
    cert=dict(input_contract=contract_pin,authority=a,
              accepted_context=a['b1_context'],accepted_seal=a['b1_seal'],accepted_parent=ctx['accepted_parent'],qualified_parent=ctx['qualified_parent'],
              project_closure=catalog,native_artifacts=f['native_artifacts'],runtime=f['runtime'],environment=f['environment'],
              lean_path=f['lean_path'],environment_lock=f['environment_lock'],external_modules=f['external_modules'],graph=a['graph'],revision_report=a['revision_report'],
              copy_map=q['copy_map']+f['copy_map'],source_mappings=q['source_mappings']+[mapping],raw_inputs=f['raw_copies'],project_sources=f['project_sources'],
              original_physical_G=q['original_physical_G'],original_global_expected=q['original_global_expected'],b1_physical_G=g,b1_global_expected=summary,
              qualified_files=q['qualified_files'],qualification_input_pins=q['qualification_input_pins'],original_pending_local_D=q['original_pending_local_D'],
              original_epoch_pins=q['original_epoch_pins'],qualified_observed_metadata=q['observed_metadata_pins'],catalog_pins=catalog_pins,evidence_pins=evidence,
              authority_D_anchors=unique(f['authority_D_anchors']+list(pin_refs(a))+[contract_pin,a['b1_seal'],a['b1_context']]),
              original_B1_mode_records=records,all_mode_barriers=barriers,historical_failed_evidence=failures,active_failed_releases=[],
              normal_search_roots=sorted(set(f['normal_search_roots']+[str(B1),str(family/'batches')])),verified_parent_formal_acceptance=True,
              formal_acceptance=False,executor_calls=0,Lean_commands=0,**dict.fromkeys(FALSE_FLAGS,False))
    cert['parent_global_expected']=map_summary(x for k in G_DOMAINS for x in cert[k])
    return cert
