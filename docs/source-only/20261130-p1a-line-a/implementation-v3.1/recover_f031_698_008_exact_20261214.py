"""F031: narrow recovery of the observed 698_008 4+4 attempt.
Fail closed on any state other than exact reduction failure or adapter memory failure.
Never alter frozen adapter or overwrite accepted objects.
"""
import pathlib,hashlib,json,importlib.util,subprocess,sys
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
A=P/'audit';R=P/'receipts';S=P/'src';L=P/'lib'
m='V31Batch698_008';n=m+'Accepted';b='698_008'
def req(ok,msg):
    if not ok:raise RuntimeError(msg)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_text())
def run(p):
    subprocess.run([sys.executable,'-u',str(p)],cwd=P,check=True)
def emit(p,s):
    req(not p.exists(),'existing recovery runner '+str(p))
    compile(s,str(p),'exec');p.write_text(s)
    print('RECOVERY_RUNNER',p.name,sha(p),flush=True)
def main():
    guard=P/'run_f031_inventory_tranche_guarded_fallback_20261212.py'
    req(sha(guard)=='33ad82ceb66e18c0388c2ac274781a5f737f5daae5399e049cb9c544dff92141','guard identity')
    spec=importlib.util.spec_from_file_location('guard',guard)
    g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
    g.check('V31Batch698_007')
    if (R/(n+'.json')).exists():
        g.check(m);print('ALREADY_ACCEPTED_NO_RECOMPILE',m,flush=True);return
    req(not (R/(m+'.local.json')).exists(),'unpaired final receipt')
    base=P/'run_group_facts_auto_contiguous_698_008_20261212.py'
    req(sha(base)=='251fa215825145aebed32f49285dd6bc83d09c22d2c82f6300ac06ad201b352f','observed runner identity')
    source=base.read_text()
    fp=A/('ROW_LOCAL_FALLBACK_'+b+'.json');fb=read(fp)
    original=A/'RowLocalFailedAttempt_inventory_tranche_8_698_008_698_008'/(m+'.lean')
    local=S/(m+'.lean')
    req(fb['module']==m and fb['subdivision']==[4,4] and fb['row_count']==8 and fb['charge']=='47138901424951249023' and fb['source_slice']=='(rows_698.drop 64).take 8','frozen demand')
    req(sha(original)==fb['original_source_sha256']=='b5b581a4e768efaf2ec473722cc2c19dec6906e41bcd5db6fdd41aeaee96de3a' and sha(local)==fb['source_sha256']=='cfb63327a29d9ef683c2528fd26fc7f5cc78697c869fd1dfe82c0c9ec14e5a3b','exact original and split')
    req(sha(original.parent/(m+'.local.strict.log'))==fb['original_failed_log_sha256']=='3efe13afddd16bc98528858532c93db23b3431d3886ad3f33601b4c587c9cf43','original failed log')
    req(original.read_text().count(fb['changed_proof'])==1 and original.read_text().replace(fb['changed_proof'],fb['exact_replacement'])==local.read_text(),'only declared proof changed')
    pending=R/(m+'.local.pending.json')
    if not pending.exists():
        fail=R/(m+'.local.strict.log');err=fail.read_text()
        count=err.count('error:')
        req(count in (1,2) and err.count('did not reduce to '+chr(96)+'isTrue'+chr(96)+' or '+chr(96)+'isFalse'+chr(96))==count and sum(('rowPart'+str(k)+'.all (numericCheck (directIntegral t a) l)' in err) for k in range(2))==count,'not exact split reduction failure')
        req(not any(L.glob(m+'*.olean*')) and not (A/(m+'LocalAudit.lean')).exists(),'partial local state')
        req(source.count("'-M8500'")==1 and source.count("fallback['subdivision']==[4,4]")==1 and source.count('range(2)')==3,'singleton runner anchors')
        s=source.replace("'-M8500'","'-M12000'").replace("fallback['subdivision']==[4,4]","fallback['subdivision']==[1]*8").replace('range(2)','range(8)').replace('GroupProductionTranche07Contiguous698007','GroupProductionTranche08Singleton698008')
        dest=P/'run_group_facts_698_008_singletons_20261214.py'
        saved=A/'RowLocalFailedAttempt_698_008_4_4_20261214'
        req(not saved.exists() and not dest.exists(),'existing recovery')
        compile(s,str(dest),'exec')
        lines=[]
        for k in range(8):lines += [f'def rowPart{k} : List Row := (rows.drop {k}).take 1',f'theorem numeric_part{k} : rowPart{k}.all (numericCheck (directIntegral t a) l)=true := by decide +kernel']
        lines += ['theorem numeric_parts_identity : '+' ++ '.join(f'rowPart{k}' for k in range(8))+' = rows := by rfl','theorem numeric_checked : rows.all (numericCheck (directIntegral t a) l)=true := by','  rw [← numeric_parts_identity]','  simp only [List.all_append, '+', '.join(f'numeric_part{k}' for k in range(8))+', Bool.and_self]']
        replacement='\n'.join(lines);new=original.read_text().replace(fb['changed_proof'],replacement)
        saved.mkdir()
        for f in (fp,local,fail):(saved/f.name).write_bytes(f.read_bytes())
        fb.update(subdivision=[1]*8,exact_replacement=replacement,source_sha256=hashlib.sha256(new.encode()).hexdigest(),prior_fallback_sha256=sha(fp),prior_failure_log_sha256=sha(fail),prior_fallback_source_sha256=sha(local))
        local.write_text(new);fp.write_text(json.dumps(fb,indent=2)+'\n')
        emit(dest,s);run(dest);g.check(m);return
    # Pending local proof is already checked; only retry the frozen adapter.
    r=read(pending)
    req(r['source_sha256']==sha(local) and r['fallback']==fb and r['fallback_record_sha256']==sha(fp),'pending local source')
    fail=R/(n+'.strict.log');err=fail.read_text()
    req(err.count('error:')==1 and 'excessive memory consumption detected' in err and 'Tactic '+chr(96)+'decide'+chr(96)+' failed' in err,'not exact adapter resource failure')
    req(not any(L.glob(n+'*.olean*')) and not (A/(n+'ProductionAudit.lean')).exists(),'partial adapter state')
    req(source.count("'-M8500'")==1 and source.count('  local_compile(m)')==1,'resume anchors')
    resume="""  rp=R/(m+'.local.pending.json')
  r=json.loads(rp.read_text())
  ns='F031'+m
  req(m=='V31Batch698_008' and r['status']=='PRODUCTION_ROW_LOCAL_PASS' and r['module']==m and r['scope']=='LOCAL_CHECKS_ONLY' and r['groupFacts_accepted'] is False,'pending local scope')
  req(r['strict_exit']==r['kernel_exit']==0 and r['compiler_sha256']==tools and r['import_lock_sha256']==lh,'pending local provenance')
  req(r['fallback']==fallback and r['fallback_record_sha256']==fh and r['source_sha256']==man[m]['source_sha256'],'pending split identity')
  req(r.get('relocation_manifest_sha256')=='d7d7ad1dda86c6899ce66ab9bcc34a4b2a527a236af2a08b981e0b45133623e0','pending relocation')
  keys=['source_checked','source_bound','sum_checked','logs_checked','geometry_checked','numeric_checked']+[f'numeric_part{k}' for k in range(2)]+['numeric_parts_identity']
  req(set(r['axioms'])=={ns+'.'+k for k in keys},'pending axiom inventory')
  for k in keys: req(r['axioms'][ns+'.'+k]==ax(R/(m+'LocalAudit.strict.log'),ns+'.'+k),'pending axiom identity '+k)
  LOCAL_RECEIPTS[m]=sha(rp);local[m]=r
  expected[m]=(L/(m+'.olean')).resolve()
  verify()
  live_check([m],m+'RowLocalResumeLiveClosure')
  print('REUSE_PENDING_LOCAL_PASS',m,LOCAL_RECEIPTS[m],flush=True)"""
    s=source.replace("'-M8500'","'-M12000'").replace('  local_compile(m)',resume)
    dest=P/'run_group_facts_698_008_adapter_resume_20261214.py';saved=A/'RowLocalAdapterFailedAttempt_698_008_20261214'
    req(not saved.exists() and not dest.exists(),'existing adapter recovery')
    compile(s,str(dest),'exec')
    saved.mkdir()
    for f in (fail,pending,S/(n+'.lean')):(saved/f.name).write_bytes(f.read_bytes())
    emit(dest,s);run(dest);g.check(m)
if __name__=='__main__':main()
