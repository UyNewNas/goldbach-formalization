"""Append-only same-family epochs. Requires the seed's exclusive cooperative writer contract."""
from contextlib import contextmanager, ExitStack
from contextvars import ContextVar
import fcntl
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import time
import uuid

import generic_common as c
from generic_common import (Reader, canonical_path, checked_open, exact_tree, map_summary, pin_file,
                            require, strict_json, unique, valid_pin)
from generic_parent import (B1_LOCK, FALSE_FLAGS, FLAGS, GENERIC_PROTOCOL as PROTOCOL, MODES,
                            RECEIPTS, actual_env, env_hash, module_path, same_bytes)

SCOPE = 'batch_boundary'
DIRS = ('helpers', 'state', 'steps', 'accepted-contexts', 'home', 'tmp')
FAMILY_META = ('base_context', 'transport', 'all_mode_barriers_manifest',
               'historical_failed_evidence_manifest', 'base_global_inputs', 'cold_readback', '_anchor')
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
METRICS = {'exit_code','stop_reason','seconds','sampled_peak_tree_rss_bytes'}
_ACTIVE = ContextVar('generic_epoch_process', default=None)


class BudgetDeferred(RuntimeError):
    """No process or attempt exists for the deferred mode."""


class ExistingFailure(RuntimeError):
    """Durable unsuccessful or ambiguous attempt. No retry."""


def _same(a,b):
    c._require_same_certificate(a,b)


def _raw(value):
    return (json.dumps(value,ensure_ascii=False,allow_nan=False,separators=(',',':'))+'\n').encode()


def _pin(path,data):
    return dict(path=str(path),bytes=len(data),sha256=hashlib.sha256(data).hexdigest())


def _document(document,path,options=()):
    anchor=valid_pin(document['_anchor'])
    require(anchor['path']==str(path),'Externally pinned document path differs')
    value=Reader().read(anchor)
    _same(value,{k:v for k,v in document.items() if k not in ('_anchor',*options)})
    return anchor


def _family(family,f):
    family=c._family_path(family)
    if '_invocation_deadline' in f:
        deadline=f['_invocation_deadline']
        require(type(deadline) is int or type(deadline) is float and math.isfinite(deadline),
                'Invalid transient invocation deadline')
    _document(f,family/'FAMILY.json',('_invocation_deadline',))
    require(f['schema']=='cell06_generic_independent_family_v1' and f['family_root']==str(family)
            and f['protocol']==PROTOCOL and f['formal_acceptance'] is False
            and all(f[k] is False for k in FALSE_FLAGS) and f['active_failed_releases']==[]
            and (f['maximum_batch_size'],f['concurrency'],f['rss_gib'],f['wall_seconds'])==(8,1,12,2400)
            and f['outer_limits']==dict(memory_mb=13107,timeout_seconds=3600,cpu_threads=1),'Family runtime/scope')
    require(not os.path.lexists(family/'INTEGRITY_FAILED.json'),'Sticky family integrity failure')
    require(f['base_context']['path']==str(family/'BASE_CONTEXT.json') and
            f['lean_path'].split(':')[0]==str(family/'objects'),'Family base/object transplant')
    require(all(p.is_dir() and not p.is_symlink() for p in (family.parent,family,family/'batches'))
            and set(family.parent.iterdir())=={family},'Unknown family namespace')
    return family


def next_owners(order,accepted,count):
    require(type(count) is int and 1<=count<=8 and len(set(order))==len(order),'Invalid 1..8 batch')
    left=[n for n in order if n not in accepted]
    require(len(left)>=count,'Cannot pad or repeat tail')
    return left[:count]


def _stage(family,name):
    require(type(name) is str and re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_-]{0,63}',name),'Invalid epoch name')
    return family/'batches'/name


def _batch_shell(stage,f,b):
    require(stage==_stage(canonical_path(f['family_root']),stage.name),'Epoch transplant')
    _document(b,stage/'BATCH.json')
    require(b['schema']=='cell06_generic_atomic_epoch_v1' and b['family']==f['_anchor'] and b['protocol']==PROTOCOL
            and b['epoch_name']==stage.name and b['formal_acceptance'] is False
            and b['P2_6_complete'] is False and b['concurrency']==1 and b['global_validation_scope']==SCOPE
            and b['failure_policy']=='atomic_all_declared_owners' and b['normal_success_recompile_allowed'] is False,
            'Batch identity/policy differs')
    require(b['environment_sha256']==env_hash(actual_env(stage,f)), 'Wrong frozen environment')


def _template(f):
    lock=Reader().read(B1_LOCK)
    template,=[i for i in lock['inputs'] if Path(i['path']).name=='OwnedSuppliersAudit.lean']
    require(template in f['code_pins'], 'Pinned owned-audit reference absent from controls')
    return Reader().raw(template).decode()


def _helper(source,project,owner):
    for n in project:
        require(re.fullmatch(r'ImbalancedChen(?:\.[A-Za-z0-9_]+)+',n),'Invalid helper import')
    source=''.join('import '+n+'\n' for n in project)+source[source.index('import Lean.Util.CollectAxioms'):]
    start=source.index('  for moduleName in #[')
    end=source.index('] do\n    let some idx',start)
    source=source[:start]+'  for moduleName in #[\n      `'+owner+source[end:]
    source=source.replace('P26_CELL01_SUPPLIER_AUDIT','P26_CELL06_AUDIT').replace(
        'p26Cell01SharedProofBodyCheck','p26Cell06SharedProofBodyCheck')
    require(all(s in source for s in ('serializedData.constants','canonical_module','original with name := aliasName',
                                      'addDeclCore 0 0 declaration')),'Missing serialized/fresh-alias kernel replay')
    return source.encode()


def parse_owned(text,owner,project,external):
    rows={}
    for line in text.splitlines():
        if line.startswith('P26_CELL06_AUDIT_'):
            kind,raw=line.removeprefix('P26_CELL06_AUDIT_').split(' ',1)
            rows.setdefault(kind,[]).append(strict_json(raw))
    imports,=rows['IMPORTS']
    require(type(imports) is list and len(imports)==len(set(imports))
            and {n for n in imports if n.startswith('ImbalancedChen.')}==set(project)
            and {n for n in imports if not n.startswith('ImbalancedChen.')}==set(external),'Wrong full import inventory')
    inv,=rows['INVENTORY']
    done,=rows['COMPLETE']
    decls,shared=rows.get('DECL',[]),rows.get('SHARED',[])
    for row in [*decls,*shared]:
        require(row['module']==owner and type(row['type']) is str and row['type'] and '⋯' not in row['type']
                and type(row['axioms']) is list and set(row['axioms'])<=ALLOWED_AXIOMS
                and all(row[k] is False for k in ('unsafe','partial','axiom')),'Invalid owner/type/axioms')
    for row in shared:
        require(row['canonical_module'] in project and row['canonical_module']!=owner and
                row['identical_metadata'] is True and row['proof_body_kernel_checked'] is True,'Invalid shared proof')
    names=[r['name'] for r in decls]
    aliases=[r['name'] for r in shared]
    require(inv['module']==owner and sorted(names)==sorted(inv['environment']) and sorted(aliases)==sorted(inv['shared'])
            and sorted(names+aliases)==sorted(inv['serialized']) and len(names+aliases)==len(set(names+aliases)),
            'Incomplete canonical/shared/serialized inventory')
    _same(done,dict(module=owner,count=len(names),shared_count=len(aliases),serialized_count=len(names+aliases)))
    return dict(canonical_count=len(names),shared_occurrences=len(aliases),modules=1,imports=imports,
                inventories={owner:inv},canonical={owner:decls},shared={owner:shared},complete=done,
                external_modules=sorted(external))


def _parse(mode,owner,text,obj,project,external):
    require('sorryAx' not in text,'Forbidden sorryAx')
    if mode=='normal':
        require(obj is not None and obj['bytes']>0,'Missing permanent normal object')
        axioms={a.strip() for group in re.findall(r'depends on axioms: \[([^\]]*)\]',text)
                for a in group.split(',') if a.strip()}
        require(axioms<=ALLOWED_AXIOMS,'Forbidden normal axiom')
        return dict(normal_object=obj,printed_axioms=sorted(axioms))
    require(obj is None,'Object on non-normal attempt')
    if mode=='stock-leanchecker':
        require('replaying '+owner in text,'Missing stock replay for requested owner')
        return dict(stock_leanchecker_exit_zero=True)
    return parse_owned(text,owner,project,external)


def _base(f):
    r=Reader()
    base=r.read(f['base_context'])
    _same(base['project_closure'],f['base_catalog'])
    require(base['formal_acceptance'] is False and base['verified_parent_formal_acceptance'] is True,
            'Cold transport is not a new owner')
    ledger=r.read(f['all_mode_barriers_manifest'])
    _same(ledger,f['all_mode_barriers'])
    require(len(ledger)==len(f['base_catalog']) and {i['module'] for i in ledger}==set(f['base_catalog'])
            and all(i['forbidden_modes']==MODES for i in ledger),'Incomplete base all-mode barriers')
    graph=r.read(f['graph'])
    order=graph['topological_order']
    require(len(order)==len(set(order)) and set(order)==set(graph['entries']),'Invalid anchored graph')
    for name in order:
        require(same_bytes(graph['entries'][name]['source'],f['project_sources'][name]),'Graph/source identity')
    cold=r.read(f['cold_readback'])
    require(cold['actual_matched'] is True and cold['baseline']==f['base_global_inputs'] and
            cold['family_root']==f['family_root'],'Cold readback transplant')
    for item in f['code_pins']:
        r.check(item)
    for path in [Path(__file__),Path(c.__file__)]:
        require(pin_file(path) in f['code_pins'],'Installed engine/storage missing from source controls')
    return dict(project_closure=dict(f['base_catalog']),accepted_since_family_base=[],all_mode_barriers=list(ledger),
                prefix_inputs=unique([f['base_context'],f['cold_readback']]+[v['selected_object'] for v in f['base_catalog'].values()]),
                sealed_epoch_namespaces={},current=f['base_context'],order=order)


def _frozen_batch(f,tip,stage,owners,helpers,whitelist,selector):
    return dict(schema='cell06_generic_atomic_epoch_v1',protocol=PROTOCOL,family=f['_anchor'],
                epoch_name=stage.name,epoch_index=len(tip['sealed_epoch_namespaces'])+1,parent_context=tip['current'],
                owners=owners,accepted_before=tip['accepted_since_family_base'],global_inputs=selector,
                helpers=helpers,whitelist=whitelist,environment_sha256=env_hash(actual_env(stage,f)),
                concurrency=1,failure_policy='atomic_all_declared_owners',global_validation_scope=SCOPE,
                normal_success_recompile_allowed=False,formal_acceptance=False,P2_6_complete=False)


def _batch_static(f,b,tip):
    owners=b['owners']
    require(owners==next_owners(tip['order'],tip['project_closure'],len(owners)) and
            b['epoch_index']==len(tip['sealed_epoch_namespaces'])+1 and b['accepted_before']==tip['accepted_since_family_base']
            and b['parent_context']==tip['current'],'Batch parent/order/index differs')
    stage=Path(b['_anchor']['path']).parent
    template=_template(f)
    helpers=[_pin(stage/'helpers'/(n+'.Owned.lean'),_helper(template,sorted(tip['project_closure'])+owners[:i+1],n))
             for i,n in enumerate(owners)]
    whitelist=_pin(stage/'WHITELIST.json',_raw(owners))
    selector=_pin(stage/'GLOBAL_INPUTS.json',_raw(_selector(f,tip,helpers,whitelist)))
    expected=_frozen_batch(f,tip,stage,owners,helpers,whitelist,selector)
    _same({k:v for k,v in b.items() if k!='_anchor'},expected)
    _same(b['_anchor'],_pin(stage/'BATCH.json',_raw(expected)))
    for item in (*helpers,whitelist,selector):
        Reader().check(item)


def _selector(f,tip,helpers,whitelist):
    return dict(protocol=PROTOCOL,family=f['_anchor'],parent_context=tip['current'],baseline=f['base_global_inputs'],
                prefix_inputs=tip['prefix_inputs'],batch_static=[*helpers,whitelist,f['cold_readback']])


def _steps(stage,b):
    pairs=[(n,m) for n in b['owners'] for m in MODES]
    attempts={}
    for owner in (stage/'steps').iterdir():
        require(owner.name in b['owners'] and not owner.is_symlink() and owner.is_dir(),'Foreign attempt owner')
        modes=list(owner.iterdir())
        require(modes,'Empty steps owner')
        for mode in modes:
            require(mode.name in MODES and not mode.is_symlink() and mode.is_dir(),'Foreign attempt mode')
            choices=list(mode.iterdir())
            require(len(choices)==1,'Empty or repeated attempt')
            attempt=choices[0]
            require(re.fullmatch(r'[0-9]+-[0-9a-f]{8}',attempt.name) and not attempt.is_symlink() and attempt.is_dir(),
                    'Foreign attempt directory')
            attempts[owner.name,mode.name]=attempt
    require(set(attempts)==set(pairs[:len(attempts)]),'Non-prefix attempt history')
    return attempts


def validate_epoch_namespace(stage:Path,extension:dict,batch:dict)->None:
    stage=canonical_path(str(stage))
    require(stage==_stage(canonical_path(extension['family_root']),stage.name) and
            batch['_anchor']['path']==str(stage/'BATCH.json'),'Foreign active epoch')
    for part in DIRS:
        p=stage/part
        require(not p.is_symlink() and p.is_dir(),'Missing or linked epoch directory')
    files=[stage/n for n in ('BATCH.json','GLOBAL_INPUTS.json','WHITELIST.json')]
    files.extend(stage/'helpers'/(n+'.Owned.lean') for n in batch['owners'])
    for p in (stage/'state').iterdir():
        require(p.name in ('GLOBAL_PRE.json','POST_INTENT.json','BATCH_ACCEPTED.json') or
                re.fullmatch(r'(PRE|POST|RESUME|DEFER)-[0-9]+\.json',p.name),'Unknown epoch state')
        files.append(p)
    for p in (stage/'accepted-contexts').iterdir():
        require((stage/'state/BATCH_ACCEPTED.json').is_file() and p.name in {n+'.json' for n in batch['owners']},
                'Unknown/unsealed context')
        files.append(p)
    for (owner,mode),attempt in _steps(stage,batch).items():
        names={p.name for p in attempt.iterdir()}
        allowed={'LOCAL_INPUTS.json','COMMAND.json','output.log','PROCESS_RETURN.json','RESULT.json','PENDING.json'}
        if mode=='normal': allowed.add('normal.olean')
        require({'COMMAND.json','LOCAL_INPUTS.json'}<=names<=allowed,'Invalid attempt sidefiles')
        if 'PROCESS_RETURN.json' in names: require('output.log' in names,'Return missing log')
        if 'RESULT.json' in names: require('PROCESS_RETURN.json' in names,'Result missing return')
        if 'PENDING.json' in names: require('RESULT.json' in names,'Marker missing result')
        files.extend(attempt/n for n in names)
    exact_tree(stage,files,DIRS)


class _Writer(c._SeedWriter):
    """Open an already anchored family. Only adopt previously validated directories."""
    def __init__(self,close,family):
        super().__init__(close,family)
        self.known={}
        self._existing(family.parent)
        fd=self._existing(family)
        fcntl.flock(fd,fcntl.LOCK_EX|fcntl.LOCK_NB)
        self.attached(family)

    def _existing(self,path):
        fd=self._open_dir(path)
        st=os.fstat(fd)
        require(st.st_uid==os.geteuid() and stat.S_IMODE(st.st_mode)==0o700,'Expected existing private directory')
        if path in self.known:
            previous,entries=self.known[path]
            require(os.path.samestat(previous,st) and set(os.listdir(fd))==entries,
                    'Existing epoch directory changed before binding')
        return self.attached(path)

    def adopt(self,dirs):
        # Before the first write, record each namespace-validated existing
        # directory. A first fd acquisition must match both identity and contents.
        self.known={p:(p.stat(follow_symlinks=False),set(os.listdir(p))) for p in dirs}

    def directory(self,path):
        require(path.is_relative_to(self.family) and '..' not in path.parts,'Outside established family')
        if path not in self.dirs:
            self.directory(path.parent)
            if path in self.known:
                self._existing(path)
            else:
                self._mkdir(path)
        return self.attached(path)


def _bytes(w,path,data):
    expected=_pin(path,data)
    with w.output(path) as out:
        out.write(data)
        out.flush()
        os.fsync(out.fileno())
    os.fsync(w.attached(path.parent))
    return Reader().check(expected)


def _put(w,path,value):
    return _bytes(w,path,_raw(value))


def _check_or_put(w,path,value):
    expected=_pin(path,_raw(value))
    if os.path.lexists(path) or w is None:
        return Reader().check(expected)
    return _put(w,path,value)


def _canonical(f,owner,obj):
    return {**obj,'path':str(module_path(Path(f['family_root']),'objects',owner,'.olean'))}


def _restore(w,f,owner,obj):
    target=_canonical(f,owner,obj)
    require(Path(obj['path']).is_relative_to(Path(f['family_root'])/'batches') and
            Path(obj['path']).parent.parent.parent.name==owner and
            Path(obj['path']).parent.parent.name=='normal' and Path(obj['path']).name=='normal.olean',
            'Foreign permanent normal artifact')
    Reader().check(obj)
    if os.path.lexists(target['path']):
        Reader().check(target)
        require(not os.path.samefile(obj['path'],target['path']),'Hardlinked selected object')
    elif w is not None:
        c._copy_seed_row(w,dict(logical=obj,physical=target))
        os.fsync(w.attached(Path(target['path']).parent))
    return target


def _family_names(f,tip,stage=None,b=None):
    family=Path(f['family_root'])
    epochs={Path(k) for k in tip['sealed_epoch_namespaces']}
    if stage is not None: epochs.add(stage)
    require(set((family/'batches').iterdir())==epochs,'Unsealed/unknown epoch or rollback')
    files={Path(f[k]['path']) for k in FAMILY_META}
    files.update(Path(i['physical']['path']) for i in f['copy_map'])
    empty={family/n for n in c._SEED_EMPTY}
    for ep,known in tip['sealed_epoch_namespaces'].items():
        files.update(map(Path,known))
        empty.update(Path(ep)/n for n in DIRS)
    for n in tip['accepted_since_family_base']:
        p=Path(tip['project_closure'][n]['selected_object']['path'])
        if os.path.lexists(p): files.add(p)
    if stage is not None:
        validate_epoch_namespace(stage,f,b)
        files.update(p for p in stage.rglob('*') if p.is_file())
        empty.update(stage/n for n in DIRS)
        for owner,mode in _steps(stage,b):
            if mode=='normal':
                p=module_path(family,'objects',owner,'.olean')
                if os.path.lexists(p): files.add(p)
    exact_tree(family,files,empty)
    dirs={family,*empty}
    for p in files|empty:
        dirs.update(d for d in p.parents if d.is_relative_to(family))
    return dirs


def _ancestor_groups(f,parent):
    cursor=valid_pin(parent)
    family=Path(f['family_root'])
    groups=[]
    seen=set()
    while cursor!=f['base_context']:
        require(cursor['path'] not in seen,'Context ancestry cycle')
        seen.add(cursor['path'])
        ctx=Reader().read(cursor)
        bp=valid_pin(ctx['batch'])
        ep=Path(bp['path']).parent
        require(ep==_stage(family,ep.name) and bp['path']==str(ep/'BATCH.json') and
                ctx['family']==f['_anchor'] and ctx['successor_authority'] is True,'Not a complete final epoch tip')
        b=dict(Reader().read(bp),_anchor=bp)
        require(cursor['path']==str(ep/'accepted-contexts'/(b['owners'][-1]+'.json')) and
                ctx['batch_seal']['path']==str(ep/'state/BATCH_ACCEPTED.json'),'Foreign last context/seal')
        groups.append((ep,b,ctx['batch_seal'],cursor))
        cursor=b['parent_context']
    return reversed(groups)


def _chain_tip(f,parent):
    tip=_base(f)
    for ep,b,seal,last in _ancestor_groups(f,parent):
        _batch_shell(ep,f,b)
        _batch_static(f,b,tip)
        validate_epoch_namespace(ep,f,b)
        state=_Epoch(ep,f,b,tip)
        state.verify_seal(seal,None,ancestry=True)
        require(tip['current']==last,'Last sealed context differs')
    require(tip['current']==parent,'Stale parent')
    return tip


def _tip(f,parent,current=None):
    tip=_chain_tip(f,parent)
    epochs={Path(n) for n in tip['sealed_epoch_namespaces']}
    if current is not None:
        require(current==_stage(Path(f['family_root']),current.name) and current not in epochs,'Invalid current epoch')
        epochs.add(current)
    require(set((Path(f['family_root'])/'batches').iterdir())==epochs,'Unknown epoch, intermediate tip or rollback')
    return tip


def _selected_tip(w,f,parent,stage=None,batch=None):
    """Classify the observed namespace under the family lock, without adopting descendants."""
    try:
        tip=_chain_tip(f,parent)
        selected={Path(p) for p in tip['sealed_epoch_namespaces']}
        if stage is not None:
            require(stage not in selected,'Epoch repeats its own ancestry')
            selected.add(stage)
        observed=set((w.family/'batches').iterdir())
        require(selected<=observed,'Missing anchored epoch directory')
        if observed==selected:
            return tip
        # Only a complete selected seal can be historical. Every later BATCH
        # must extend this exact tip, in order, with the frozen static controls.
        if stage is not None:
            _batch_static(f,batch,tip)
            validate_epoch_namespace(stage,f,batch)
            seal=pin_file(stage/'state/BATCH_ACCEPTED.json')
            _Epoch(stage,f,batch,tip).verify_seal(seal,None,ancestry=True)
        descendants=[]
        for ep in observed-selected:
            require(ep==_stage(w.family,ep.name) and stat.S_ISDIR(ep.lstat().st_mode),
                    'Unexpected epoch sibling')
            bp=pin_file(ep/'BATCH.json')
            child=dict(Reader().read(bp),_anchor=bp)
            _batch_shell(ep,f,child)
            require(type(child['epoch_index']) is int,'Malformed descendant index')
            descendants.append((ep,child))
        descendants.sort(key=lambda pair: pair[1]['epoch_index'])
        for i,(ep,child) in enumerate(descendants):
            _batch_static(f,child,tip)
            validate_epoch_namespace(ep,f,child)
            seal_path=ep/'state/BATCH_ACCEPTED.json'
            terminal=i+1==len(descendants)
            if not terminal or os.path.lexists(seal_path):
                _Epoch(ep,f,child,tip).verify_seal(pin_file(seal_path),None,ancestry=True,
                                                   allow_unissued_contexts=terminal)
                if terminal:
                    _family_names(f,tip)
            else:
                _family_names(f,tip,ep,child)
    except Exception as exc:
        _sticky(w,exc)
        raise
    raise c.IntegrityError('Selected epoch has a genuine later epoch')


def validate_epoch_parent(family:Path,extension:dict,parent_pin:dict,current_epoch:Path|None=None)->dict:
    with c.ReadOnlyGuard():
        family=_family(family,extension)
        tip=_tip(extension,parent_pin,current_epoch)
        batch=None
        if current_epoch is not None:
            bp=pin_file(current_epoch/'BATCH.json')
            batch=dict(Reader().read(bp),_anchor=bp)
            _batch_shell(current_epoch,extension,batch)
            _batch_static(extension,batch,tip)
        _family_names(extension,tip,current_epoch,batch)
        return tip


def _foreign(f,stage,owner):
    roots={canonical_path(p) for p in f['normal_search_roots']}|{c._SEED_ROOT}
    # Walk all registered histories; any matching attempt, even an unknown
    # interruption, forbids a new process. No failed-source release in this family.
    for root in roots:
        require(root.resolve(strict=True)==root and root.is_dir(),'Missing historical search root')
        def failure(exc):
            raise exc
        for directory,children,_ in os.walk(root,followlinks=False,onerror=failure):
            if 'steps' not in children: continue
            steps=Path(directory)/'steps'
            require(not steps.is_symlink(),'Linked attempt namespace')
            branch=steps/owner
            if not os.path.lexists(branch): continue
            require(not branch.is_symlink() and branch.is_dir(),'Invalid historical owner directory')
            if steps==stage/'steps': continue
            for mode in MODES:
                candidate=branch/mode
                if not os.path.lexists(candidate): continue
                require(not candidate.is_symlink() and candidate.is_dir(),'Invalid historical mode directory')
                for attempt in candidate.iterdir():
                    require(not attempt.is_symlink() and attempt.is_dir(),'Invalid foreign attempt')
                    if os.path.lexists(attempt/'COMMAND.json'):
                        raise c.IntegrityError('Foreign successful/failed/unknown COMMAND: '+str(attempt))




def _authorize(f,b,tip,owner,mode):
    require(mode in MODES and owner in b['owners'] and owner not in tip['project_closure'] and
            all(row['module']!=owner for row in tip['all_mode_barriers']),'Inherited/all-mode barrier or owner outside batch')
    stage=Path(b['_anchor']['path']).parent
    require(not os.path.lexists(stage/'steps'/owner/mode),'Existing same-mode attempt forbids execution')
    pairs=[(n,m) for n in b['owners'] for m in MODES]
    attempts=_steps(stage,b)
    require(len(attempts)<len(pairs) and pairs[len(attempts)]==(owner,mode),'Not next serial mode')
    _foreign(f,stage,owner)


def authorize_mode(extension:dict,batch:dict,owner:str,mode:str)->None:
    stage=canonical_path(batch['_anchor']['path']).parent
    f=extension
    _family(stage.parent.parent,f)
    _batch_shell(stage,f,batch)
    require(mode in MODES and owner in batch['owners'] and owner not in f['base_catalog'],'Unauthorized inherited mode')
    tip=validate_epoch_parent(stage.parent.parent,f,batch['parent_context'],stage)
    _batch_static(f,batch,tip)
    _authorize(f,batch,tip,owner,mode)
    # Direct permission queries must establish that earlier modes succeeded.
    # The run path already holds their replayed records in the command-local epoch.
    if _steps(stage,batch) or any((stage/'state').iterdir()):
        state=_Epoch(stage,f,batch,tip)
        state.pre_anchor(None)
        state.recover(None)
        state.delta()


def freeze_epoch(family:Path,extension:dict,parent_pin:dict,name:str,count:int)->dict:
    f=extension
    family=_family(family,f)
    stage=_stage(family,name)
    require(type(count) is int and 1<=count<=8,'Invalid count')
    with c.SeedWriteGuard(family), ExitStack() as close:
        w=_Writer(close,family)
        _family(family,f)
        # Wrong external parent, an intermediate tip, or selecting a parent
        # with a later epoch is a caller error. Never poison the live successor.
        valid_pin(parent_pin)
        if parent_pin['path']==f['base_context']['path']:
            # FAMILY independently identifies this pin. Byte corruption is an
            # anchored integrity event; a different caller-supplied pin is not.
            require(parent_pin==f['base_context'],'Wrong external base pin')
        else:
            path=canonical_path(parent_pin['path'])
            require(path.parent.name=='accepted-contexts' and path.parent.parent.parent==family/'batches',
                    'Foreign parent context path')
            selected=Reader().read(parent_pin)
            require(selected.get('schema')=='cell06_generic_accepted_prefix_v1' and
                    selected.get('family')==f['_anchor'] and selected.get('successor_authority') is True and
                    selected.get('formal_acceptance') is True,'Caller must select a complete sealed tip')
        tip=_selected_tip(w,f,parent_pin)
        require(not os.path.lexists(stage),'Occupied epoch name')
        owners=next_owners(tip['order'],tip['project_closure'],count)
        try:
            w.adopt(_family_names(f,tip))
            for owner in tip['accepted_since_family_base']:
                _restore(w,f,owner,tip['project_closure'][owner]['normal_success_artifact'])
            template=_template(f)
            w.directory(stage)
            for n in DIRS: w.directory(stage/n)
            helpers=[_bytes(w,stage/'helpers'/(owner+'.Owned.lean'),
                            _helper(template,sorted(tip['project_closure'])+owners[:i+1],owner))
                     for i,owner in enumerate(owners)]
            whitelist=_put(w,stage/'WHITELIST.json',owners)
            selector=_put(w,stage/'GLOBAL_INPUTS.json',_selector(f,tip,helpers,whitelist))
            value=_frozen_batch(f,tip,stage,owners,helpers,whitelist,selector)
            bp=_put(w,stage/'BATCH.json',value)
            b={**value,'_anchor':bp}
            _batch_static(f,b,tip)
            _family_names(f,tip,stage,b)
            return bp
        except Exception as exc:
            _sticky(w,exc)
            raise


def _sticky(w,exc):
    w.attached(w.family)
    try:
        _put(w,w.family/'INTEGRITY_FAILED.json',dict(detail=str(exc),formal_acceptance=False,observed_unix_ns=time.time_ns()))
    except FileExistsError:
        pass


def _process_output(path):
    cap=_ACTIVE.get()
    require(cap is not None and path in cap['outputs'],'No authorized attempt output')
    return cap['writer'].output(path)


def _tree_rss(pid):
    todo,seen,total=[pid],set(),0
    while todo:
        current=todo.pop()
        if current in seen: continue
        seen.add(current)
        try:
            root=Path('/proc')/str(current)
            match=re.search(r'(?m)^VmRSS:\s+(\d+)\s+kB',(root/'status').read_text())
            if match: total+=int(match[1])*1024
            for children in (root/'task').glob('*/children'):
                todo.extend(map(int,children.read_text().split()))
        except (FileNotFoundError,ProcessLookupError):
            continue
    return total


def authorized_real_executor(mode,owner,argv,cwd,env,log,timeout,rss):
    cap=_ACTIVE.get()
    require(cap is not None and cap['real'] and cap['args']==(mode,owner,argv,cwd,env,log,timeout,rss)
            and not cap['used'],'No exact one-use authorized process')
    cap['used']=True
    started=time.monotonic()
    peak=0
    reason=None
    with _process_output(log) as out:
        token=c._epoch_spawn.set((argv[0],argv,cwd,env))
        try:
            process=subprocess.Popen(argv,cwd=cwd,env=env,stdout=out,stderr=subprocess.STDOUT,start_new_session=True)
        finally:
            c._epoch_spawn.reset(token)
        try:
            while process.poll() is None:
                total=_tree_rss(process.pid)
                peak=max(peak,total)
                if total>rss: reason='aggregate_tree_rss_limit'
                if shutil.disk_usage(cwd).free<512*1024**2: reason='disk_reserve_512_MiB'
                if time.monotonic()-started>timeout: reason='wall_timeout'
                if reason: break
                time.sleep(0.1)
        finally:
            # Clean the entire private process group, even on a supervisor error
            # or when its leader exits before a descendant.
            try: os.killpg(process.pid,signal.SIGKILL)
            except ProcessLookupError: pass
            code=process.wait()
            out.flush()
            os.fsync(out.fileno())
    return dict(exit_code=code,stop_reason=reason,seconds=time.monotonic()-started,sampled_peak_tree_rss_bytes=peak)


def _metrics(value):
    require(type(value) is dict and set(value)==METRICS and type(value['exit_code']) is int
            and (value['stop_reason'] is None or type(value['stop_reason']) is str and value['stop_reason'])
            and type(value['seconds']) in (int,float) and math.isfinite(value['seconds']) and value['seconds']>=0
            and type(value['sampled_peak_tree_rss_bytes']) is int and value['sampled_peak_tree_rss_bytes']>=0,
            'Invalid exact process metrics')
    return value


def _snapshot(s,w,purpose):
    require(purpose in ('PRE','RESUME','POST'),'Unknown byte boundary')
    s.namespace()
    started=time.monotonic()
    actual=[]
    mismatches=[]
    for item in s.domain:
        try:
            observed=c._observed_G_pin(item)
            actual.append(observed)
            if item!=observed: mismatches.append(dict(expected=item,actual=observed))
        except (OSError,c.IntegrityError) as exc:
            mismatches.append(dict(expected=item,error=str(exc)))
    summary=map_summary(actual)
    s.namespace()
    now=time.time_ns()
    value=dict(protocol=PROTOCOL,purpose=purpose,global_validation_scope=SCOPE,family=s.f['_anchor'],
               batch=s.b['_anchor'],global_inputs=s.b['global_inputs'],files_checked=summary['files'],
               bytes_read=summary['bytes'],actual_map_sha256=summary['map_sha256'],matched=not mismatches,
               mismatches=mismatches,checked_unix_ns=now,seconds=time.monotonic()-started,formal_acceptance=False)
    stamp=now
    if purpose=='POST':
        intent,spec=s.check_post_intent()
        value['post_intent']=intent
        stamp=spec['reserved_unix_ns']
    result=_put(w,s.stage/'state'/f'{purpose}-{stamp}.json',value)
    if purpose=='POST':
        s.registered_post[result['path']]=result
    require(not mismatches,'Global '+purpose+' mismatch; see '+result['path'])
    return result


class _Epoch:
    def __init__(self,stage,f,b,tip):
        self.stage,self.f,self.b,self.tip=stage,f,b,tip
        self.state=stage/'state'
        self.history=[]
        self.pending={}
        self.local_rows={}
        self.pairs=[(n,m) for n in b['owners'] for m in MODES]
        self.env=actual_env(stage,f)
        self.domain=unique([*Reader().read(f['base_global_inputs']),*tip['prefix_inputs'],*b['helpers'],
                            b['whitelist'],f['cold_readback'],b['global_inputs'],f['base_global_inputs'],f['_anchor'],b['_anchor']])
        self.summary=map_summary(self.domain)
        self.pre=None
        self.ancestor_missing=set()
        self.registered_post=self.post_files()

    def post_files(self):
        paths=list(self.state.glob('POST-*.json'))
        intent=self.state/'POST_INTENT.json'
        if os.path.lexists(intent): paths.append(intent)
        return {str(p):pin_file(p) for p in paths}

    def check_post_registration(self):
        require(self.post_files()==self.registered_post,'Unexpected POST state appeared, disappeared or changed')

    def receipt_prefix(self,count):
        require(type(count) is int and 0<=count<=len(self.history),'Recorded successes missing from durable history')
        return [r['marker'] for r in self.history[:count]]

    def post_spec(self,stamp):
        require(type(stamp) is int and stamp>0 and [(r['owner'],r['mode']) for r in self.history]==self.pairs,
                'POST requires all ordered successes')
        return dict(schema='cell06_generic_post_intent_v1',protocol=PROTOCOL,family=self.f['_anchor'],
                    batch=self.b['_anchor'],global_pre=self.pre,pending_mode_receipts=self.receipt_prefix(len(self.pairs)),
                    mode_delta=map_summary(self.mode_delta()),reserved_unix_ns=stamp,formal_acceptance=False)

    def check_post_intent(self):
        item=self.registered_post.get(str(self.state/'POST_INTENT.json'))
        require(item is not None,'No registered POST intent')
        spec=Reader().read(item)
        _same(spec,self.post_spec(spec['reserved_unix_ns']))
        return item,spec

    def namespace(self):
        self.check_post_registration()
        _family_names(self.f,self.tip,self.stage,self.b)

    def project(self,owner):
        return [*self.tip['project_closure'],*self.b['owners'][:self.b['owners'].index(owner)+1]]

    def local(self,owner):
        i=self.b['owners'].index(owner)
        rows=[self.f['project_sources'][owner],self.b['helpers'][i],*self.f['code_pins'],
              *self.f['runtime'].values(),*self.f['authority_D_anchors']]
        for record in self.history:
            rows.extend(record[k] for k in RECEIPTS)
            if record['object']: rows.append(record['object'])
        rows.extend(_canonical(self.f,n,record['object']) for n,record in self.pending.items())
        return unique(rows)

    def identity(self,owner,mode):
        if mode=='normal':
            argv=[self.f['runtime']['lean']['path'],*FLAGS,'-o','__NORMAL_OUTPUT__',self.f['project_sources'][owner]['path']]
        elif mode=='stock-leanchecker':
            argv=[self.f['runtime']['leanchecker']['path'],'--verbose',owner]
        else:
            argv=[self.f['runtime']['lean']['path'],*FLAGS,self.b['helpers'][self.b['owners'].index(owner)]['path']]
        return dict(protocol=PROTOCOL,family=self.f['_anchor'],batch=self.b['_anchor'],key=owner,mode=mode,
                    global_validation_scope=SCOPE,batch_pre=self.pre,environment_sha256=env_hash(self.env),
                    argv=argv,cwd=str(self.stage.parent.parent/'project'),timeout=2400,rss_bytes=12*1024**3)

    def report(self,item,kind):
        p=canonical_path(valid_pin(item)['path'])
        r=Reader().read(item)
        stamp=r['checked_unix_ns']
        if kind=='POST':
            intent,spec=self.check_post_intent()
            stamp=spec['reserved_unix_ns']
            require(r.get('post_intent')==intent and self.registered_post.get(str(p))==item and
                    type(r['checked_unix_ns']) is int and r['checked_unix_ns']>=stamp,'Unbound POST history or observation')
        require(type(r['checked_unix_ns']) is int and p==self.state/f"{kind}-{stamp}.json"
                and r['purpose']==kind and r['protocol']==PROTOCOL and r['global_validation_scope']==SCOPE and
                r['family']==self.f['_anchor'] and r['batch']==self.b['_anchor'] and r['global_inputs']==self.b['global_inputs']
                and r['matched'] is True and r['mismatches']==[] and r['formal_acceptance'] is False
                and (r['files_checked'],r['bytes_read'],r['actual_map_sha256'])==
                (self.summary['files'],self.summary['bytes'],self.summary['map_sha256']),'Invalid full '+kind+' boundary')
        return r

    def pre_anchor(self,w):
        p=self.state/'GLOBAL_PRE.json'
        existing=list(self.state.glob('PRE-*.json'))
        require(len(existing)<=1,'Multiple PRE reports')
        if p.exists():
            self.pre=Reader().read(pin_file(p))['snapshot']
            _same(Reader().read(pin_file(p)),dict(snapshot=self.pre,formal_acceptance=False))
            require(existing==[Path(self.pre['path'])],'PRE anchor/report mismatch')
        else:
            require(not self.history and not _steps(self.stage,self.b) and w is not None,'Attempt without immutable PRE')
            self.pre=pin_file(existing[0]) if existing else _snapshot(self,w,'PRE')
            self.report(self.pre,'PRE')
            _put(w,p,dict(snapshot=self.pre,formal_acceptance=False))
        self.report(self.pre,'PRE')

    def _check_local(self,rows):
        for item in rows: Reader().check(item)

    def _record(self,owner,mode,attempt,w,*,started=None,ancestry=False):
        cp=pin_file(attempt/'COMMAND.json')
        command=Reader().read(cp)
        ident=self.identity(owner,mode)
        argv=[str(attempt/'normal.olean') if a=='__NORMAL_OUTPUT__' else a for a in ident['argv']]
        lp=command['local_inputs']
        require(lp['path']==str(attempt/'LOCAL_INPUTS.json') and type(command['started_unix_ns']) is int
                and command['started_unix_ns']>0,'COMMAND local input path/time')
        _same(command,dict(identity=ident,environment=self.env,actual_argv=argv,local_inputs=lp,
                           started_unix_ns=command['started_unix_ns']))
        local=self.local(owner)
        _same(Reader().read(lp),local)
        self.local_rows.update((i['path'],i) for i in local)
        if not ancestry: self._check_local(local)
        rp=attempt/'PROCESS_RETURN.json'
        if not rp.exists():
            raise ExistingFailure('Unknown COMMAND, no durable process return; never retry')
        retp=pin_file(rp)
        ret=Reader().read(retp)
        metrics=_metrics(ret['process_result'])
        log=pin_file(attempt/'output.log')
        obj=pin_file(attempt/'normal.olean') if (attempt/'normal.olean').exists() else None
        _same(ret,dict(protocol=PROTOCOL,identity=ident,command=cp,log=log,object=obj,process_result=metrics,
                       status='PROCESS_RETURNED_PENDING_LOCAL_AND_GLOBAL_CHECKS',formal_acceptance=False))
        parsed=None
        error=None
        if metrics['exit_code']==0 and metrics['stop_reason'] is None:
            try:
                parsed=_parse(mode,owner,Reader().raw(log).decode(),obj,self.project(owner),self.f['external_modules'])
            except Exception as exc:
                error=str(exc)
        base=dict(**metrics,protocol=PROTOCOL,global_validation_scope=SCOPE,command=cp,process_return=retp,log=log,
                  local_post=dict(inputs=lp,all_local_files_matched=True,file_count=len(local)),object=obj,
                  formal_acceptance=False,mode_validation_error=error)
        rpath=attempt/'RESULT.json'
        if rpath.exists():
            result_pin=pin_file(rpath)
            result=Reader().read(result_pin)
            require('mode_validation_error' in result and result['mode_validation_error'] is None,
                    'Missing or recorded validation error blocks promotion')
            timing=result['timings']
            require(set(timing)=={'process_seconds','local_D_post_seconds'} and timing['process_seconds']==metrics['seconds']
                    and type(timing['local_D_post_seconds']) in (float,int) and math.isfinite(timing['local_D_post_seconds'])
                    and timing['local_D_post_seconds']>=0,'Result timing differs')
            expected=dict(base,timings=timing)
            if 'recovery_local_post' in result:
                observed=result['recovery_local_post']['observed_unix_ns']
                require(type(observed) is int and observed>=command['started_unix_ns'],'Invalid recovery observation time')
                expected['recovery_local_post']=dict(scope='actual_recovery_time',observed_unix_ns=observed)
            _same(result,expected)
        else:
            require(w is not None,'Missing sealed result')
            before=time.monotonic()
            self._check_local(local)
            self.namespace()
            result=dict(base,timings=dict(process_seconds=metrics['seconds'],local_D_post_seconds=time.monotonic()-before))
            if started is None:
                result['recovery_local_post']=dict(scope='actual_recovery_time',observed_unix_ns=time.time_ns())
            result_pin=_put(w,rpath,result)
        marker_path=attempt/'PENDING.json'
        if metrics['exit_code']!=0 or metrics['stop_reason'] is not None or error is not None:
            require(not os.path.lexists(marker_path),'Failed mode has success marker')
            raise ExistingFailure('Durable failed/stopped/invalid attempt: '+str(attempt))
        if mode=='normal':
            target=_restore(w,self.f,owner,obj)
            if not os.path.lexists(target['path']): self.ancestor_missing.add(target['path'])
        status='NORMAL_SUCCEEDED_PENDING_GLOBAL' if mode=='normal' else 'PROCESS_VALIDATED_PENDING_GLOBAL'
        marker=dict(protocol=PROTOCOL,status=status,identity=ident,result=result_pin,process_return=retp,validated=parsed,
                    formal_acceptance=False,batch_post=None,P2_6_complete=False)
        mp=_check_or_put(w,marker_path,marker)
        record=dict(owner=owner,mode=mode,marker=mp,command=cp,log=log,result=result_pin,local_inputs=lp,
                    process_return=retp,object=obj,validated=parsed)
        self.history.append(record)
        if mode=='normal': self.pending[owner]=record

    def recover(self,w,*,ancestry=False):
        attempts=_steps(self.stage,self.b)
        for owner,mode in self.pairs[:len(attempts)]:
            self._record(owner,mode,attempts[owner,mode],w,ancestry=ancestry)
        if not ancestry:
            for owner in set(self.b['owners'])-self.pending.keys():
                require(not os.path.lexists(module_path(self.stage.parent.parent,'objects',owner,'.olean')),
                        'Canonical without successful normal')
            self.namespace()

    def run_mode(self,w,owner,mode,executor,deadline):
        _authorize(self.f,self.b,self.tip,owner,mode)
        require(shutil.disk_usage(self.stage).free>1024**3,'Insufficient per-mode 1 GiB reserve')
        self.namespace()
        local=self.local(owner)
        self._check_local(local)
        # Guard anchor/code mutations even when the caller is a direct API client.
        for item in (self.b['whitelist'],self.b['global_inputs'],self.tip['current'],self.f['graph']):
            Reader().check(item)
        self.pre_anchor(None)
        self.check_defers()
        _document(self.b,self.stage/'BATCH.json')
        _document(self.f,self.stage.parent.parent/'FAMILY.json',('_invocation_deadline',))
        ident=self.identity(owner,mode)
        attempt=self.stage/'steps'/owner/mode/(str(time.time_ns())+'-'+uuid.uuid4().hex[:8])
        actual=[str(attempt/'normal.olean') if arg=='__NORMAL_OUTPUT__' else arg for arg in ident['argv']]
        if min(deadline,self.f['_invocation_deadline'])-time.monotonic()<2700:
            now=time.time_ns()
            _put(w,self.state/f'DEFER-{now}.json',dict(protocol=PROTOCOL,family=self.f['_anchor'],
                 batch=self.b['_anchor'],pre=self.pre,owner=owner,mode=mode,completed=len(self.history),
                 pending_mode_receipts=self.receipt_prefix(len(self.history)),observed_unix_ns=now,
                 unstarted=True,formal_acceptance=False))
            raise BudgetDeferred('Unstarted '+owner+' '+mode+' deferred before COMMAND')
        lp=_put(w,attempt/'LOCAL_INPUTS.json',local)
        cp=_put(w,attempt/'COMMAND.json',dict(identity=ident,environment=self.env,actual_argv=actual,local_inputs=lp,
                                             started_unix_ns=time.time_ns()))
        log=attempt/'output.log'
        args=(mode,owner,actual,ident['cwd'],dict(self.env),log,ident['timeout'],ident['rss_bytes'])
        require(_ACTIVE.get() is None,'Nested executor')
        allowed={log}
        if mode=='normal': allowed.add(attempt/'normal.olean')
        token=_ACTIVE.set(dict(args=args,outputs=allowed,writer=w,used=False,real=executor is authorized_real_executor))
        try:
            metrics=executor(*args)
        finally:
            _ACTIVE.reset(token)
        obj=pin_file(attempt/'normal.olean') if (attempt/'normal.olean').exists() else None
        for path in [log,*([Path(obj['path'])] if obj else [])]:
            with checked_open(path) as stream: os.fsync(stream.fileno())
        _put(w,attempt/'PROCESS_RETURN.json',dict(protocol=PROTOCOL,identity=ident,command=cp,log=pin_file(log),
                object=obj,process_result=metrics,status='PROCESS_RETURNED_PENDING_LOCAL_AND_GLOBAL_CHECKS',formal_acceptance=False))
        self.namespace()
        self._record(owner,mode,attempt,w,started=True)
        self.namespace()

    def check_defer(self,item):
        value=Reader().read(item)
        count=value['completed']
        stamp=value['observed_unix_ns']
        require(type(count) is int and 0<=count<len(self.pairs) and type(stamp) is int and stamp>0 and
                item['path']==str(self.state/f'DEFER-{stamp}.json'),'Foreign DEFER report')
        owner,mode=self.pairs[count]
        _same(value,dict(protocol=PROTOCOL,family=self.f['_anchor'],batch=self.b['_anchor'],pre=self.pre,owner=owner,
                         mode=mode,completed=count,pending_mode_receipts=self.receipt_prefix(count),
                         observed_unix_ns=stamp,unstarted=True,formal_acceptance=False))

    def check_defers(self):
        for path in self.state.glob('DEFER-*.json'):
            self.check_defer(pin_file(path))

    def mode_delta(self):
        rows=list(self.local_rows.values())
        for record in self.history:
            rows.extend(record[k] for k in RECEIPTS)
            if record['object']: rows.append(record['object'])
        return unique(rows)

    def delta(self):
        self.check_post_registration()
        rows=self.mode_delta()
        for p in self.state.iterdir():
            if p.name=='BATCH_ACCEPTED.json': continue
            item=pin_file(p)
            if p.name=='GLOBAL_PRE.json':
                _same(Reader().read(item),dict(snapshot=self.pre,formal_acceptance=False))
            elif p.name=='POST_INTENT.json':
                self.check_post_intent()
            elif p.name.startswith('DEFER-'):
                self.check_defer(item)
            else:
                self.report(item,p.name.split('-')[0])
            rows.append(item)
        return unique(rows)

    def seal_body(self,post,delta):
        require([(r['owner'],r['mode']) for r in self.history]==self.pairs,'Incomplete atomic batch')
        return dict(schema='cell06_generic_atomic_seal_v1',protocol=PROTOCOL,status='BATCH_ACCEPTED',
                    family=self.f['_anchor'],batch=self.b['_anchor'],parent_context=self.b['parent_context'],
                    global_validation_scope=SCOPE,global_pre=self.pre,global_post=post,owners=self.b['owners'],
                    pending_mode_receipts=[r['marker'] for r in self.history],delta_inputs=delta,formal_acceptance=True,
                    **dict.fromkeys(FALSE_FLAGS,False))

    def contexts(self,seal,w,*,allow_unissued=False):
        tip=self.tip
        paths=[]
        for i,owner in enumerate(self.b['owners']):
            normal=self.pending[owner]['object']
            canonical=_canonical(self.f,owner,normal)
            tip['project_closure'][owner]=dict(source=self.f['project_sources'][owner],selected_object=canonical,
                normal_success_artifact=normal,origin='accepted_generic_original_three_modes')
            tip['accepted_since_family_base'].append(owner)
            records=self.history[3*i:3*i+3]
            barrier=dict(module=owner,status='accepted_generic_three_modes_forbidden',forbidden_modes=list(MODES),
                         original_mode_records=[{k:r[k] for k in ('owner','mode',*RECEIPTS,'object')} for r in records])
            tip['all_mode_barriers'].append(barrier)
            value=dict(schema='cell06_generic_accepted_prefix_v1',protocol=PROTOCOL,family=self.f['_anchor'],
                       batch=self.b['_anchor'],batch_seal=seal,accepted_parent=tip['current'],epoch_parent=self.b['parent_context'],
                       project_closure=tip['project_closure'],accepted_since_family_base=tip['accepted_since_family_base'],
                       accepted_in_this_batch=self.b['owners'][:i+1],successor_authority=i+1==len(self.b['owners']),
                       inherited_all_mode_barriers=self.f['all_mode_barriers_manifest'],
                       new_all_mode_barriers=tip['all_mode_barriers'][len(self.f['base_catalog']):],
                       native_artifacts=self.f['native_artifacts'],runtime=self.f['runtime'],lean_path=self.f['lean_path'],
                       global_validation_scope=SCOPE,formal_acceptance=True,**dict.fromkeys(FALSE_FLAGS,False))
            path=self.stage/'accepted-contexts'/(owner+'.json')
            if allow_unissued and not os.path.lexists(path):
                # A stale caller can observe a later seal before its final
                # contexts were emitted. Derive the identity without writing.
                tip['current']=_pin(path,_raw(value))
            else:
                tip['current']=_check_or_put(w,path,value)
            paths.extend([tip['current'],canonical])
        validate_epoch_namespace(self.stage,self.f,self.b)
        files=[str(p) for p in self.stage.rglob('*') if p.is_file()]
        tip['sealed_epoch_namespaces'][str(self.stage)]=sorted(files)
        tip['prefix_inputs']=unique([*tip['prefix_inputs'],*paths,seal,self.b['_anchor'],self.b['global_inputs'],
                self.b['whitelist'],*self.b['helpers'],*self.delta()])
        return seal

    def verify_seal(self,seal,w,*,ancestry=False,allow_unissued_contexts=False):
        value=Reader().read(seal)
        self.pre_anchor(None)
        self.recover(w,ancestry=ancestry)
        post=value['global_post']
        self.report(post,'POST')
        require(list(self.state.glob('POST-*.json'))==[Path(post['path'])],'Duplicate/missing sealed POST')
        delta=self.delta()
        _same(value,self.seal_body(post,delta))
        for item in delta:
            # Only metadata-validation on the way to an existing-family writer may
            # defer a missing selected clone. Permanent originals were byte checked.
            if item['path'] not in self.ancestor_missing: Reader().check(item)
        if not ancestry:
            # Idempotent active-seal/context recovery also reads all current
            # physical G bytes. The original sealed PRE/POST reports stay fixed.
            for item in self.domain: c._checked_G_pin(item)
        return self.contexts(seal,w,allow_unissued=allow_unissued_contexts)

    def finish(self,w):
        self._check_local(self.delta())
        self.namespace()
        # register only records present before any new mode plus our own exclusive
        # writes. Foreign additions during the executor are caught after true RETURN.
        intent_path=self.state/'POST_INTENT.json'
        if str(intent_path) not in self.registered_post:
            require(not self.registered_post,'Unregistered historical POST')
            item=_put(w,intent_path,self.post_spec(time.time_ns()))
            self.registered_post[str(intent_path)]=item
        _,spec=self.check_post_intent()
        reserved=self.state/f"POST-{spec['reserved_unix_ns']}.json"
        post=self.registered_post.get(str(reserved))
        if post is None:
            require(len(self.registered_post)==1,'Unexpected POST beyond intent')
            post=_snapshot(self,w,'POST')
        else:
            require(len(self.registered_post)==2,'Multiple historical POST reports')
            self.report(post,'POST')
            # Even a fully bound saved report is never the sole physical POST
            # evidence on crash recovery. Perform the complete read again before seal.
            for item in self.domain: c._checked_G_pin(item)
        self.report(post,'POST')
        delta=self.delta()
        self._check_local(delta)
        self.namespace()
        seal=_put(w,self.state/'BATCH_ACCEPTED.json',self.seal_body(post,delta))
        return self.contexts(seal,w)


def run_batch(stage:Path,extension:dict,batch:dict,executor=authorized_real_executor)->dict:
    started=time.monotonic()
    f,b=extension,batch
    stage=canonical_path(str(stage))
    family=_family(stage.parent.parent,f)
    _batch_shell(stage,f,b)
    require('_invocation_deadline' in f,'Missing bounded invocation deadline')
    deadline=min(started+3570,f['_invocation_deadline'])
    with c.SeedWriteGuard(family),ExitStack() as close:
        w=_Writer(close,family)
        _family(family,f)
        tip=_selected_tip(w,f,b['parent_context'],stage,b)
        try:
            _batch_static(f,b,tip)
            w.adopt(_family_names(f,tip,stage,b))
            for owner in tip['accepted_since_family_base']:
                _restore(w,f,owner,tip['project_closure'][owner]['normal_success_artifact'])
            s=_Epoch(stage,f,b,tip)
            sealed=stage/'state/BATCH_ACCEPTED.json'
            if sealed.exists():
                result=s.verify_seal(pin_file(sealed),w)
                _family_names(f,s.tip)
                return result
            had_pre=bool(list(s.state.glob('PRE-*.json')))
            if not had_pre:
                require(not any(s.state.iterdir()),'Boundary history without PRE')
            s.pre_anchor(w)
            s.recover(w)
            s.delta()  # Authenticate earlier boundary/defer reports before any new COMMAND.
            if list(s.state.glob('POST-*.json')):
                require(len(s.history)==len(s.pairs),'POST before all declared modes completed')
            if had_pre: _snapshot(s,w,'RESUME')
            for owner,mode in s.pairs[len(s.history):]:
                s.run_mode(w,owner,mode,executor,deadline)
            result=s.finish(w)
            _family_names(f,s.tip)
            return result
        except (BudgetDeferred,ExistingFailure):
            raise
        except Exception as exc:
            _sticky(w,exc)
            raise
