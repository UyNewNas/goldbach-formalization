"""Resume only 698_006's frozen adapter after the successful local singleton stage.
No Lean source changes. Retain failed log and pending local evidence.
"""
import pathlib,hashlib,json
P=pathlib.Path('/workspace/f031-v31-production.XNzm8V')
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    base=P/'run_group_facts_698_006_singletons_20261214.py'
    req(sha(base)=='b3f96cba5fc2228dd7ef06679981cac2165e922de307b246e529ea7967e0593e','singleton runner identity')
    s=base.read_text()
    def replace(a,b):
        nonlocal s
        req(s.count(a)==1,'anchor '+a)
        s=s.replace(a,b)
    # No changes to numerical proof or adapter sources. Increase resource ceiling
    # only for this resumed invocation, within the submitted task memory budget.
    replace("'-M8500'","'-M12000'")
    replace('  local_compile(m)', '''  rp=R/(m+'.local.pending.json')
  r=json.loads(rp.read_text())
  ns='F031'+m
  req(m=='V31Batch698_006' and r['status']=='PRODUCTION_ROW_LOCAL_PASS' and r['module']==m and r['scope']=='LOCAL_CHECKS_ONLY' and r['groupFacts_accepted'] is False,'pending local scope')
  req(r['strict_exit']==r['kernel_exit']==0 and r['compiler_sha256']==tools and r['import_lock_sha256']==lh,'pending local provenance')
  req(r['fallback']==fallback and r['fallback_record_sha256']==fh and r['source_sha256']==man[m]['source_sha256'],'pending split identity')
  req(r.get('relocation_manifest_sha256')=='d7d7ad1dda86c6899ce66ab9bcc34a4b2a527a236af2a08b981e0b45133623e0','pending relocation')
  keys=['source_checked','source_bound','sum_checked','logs_checked','geometry_checked','numeric_checked']+[f'numeric_part{k}' for k in range(8)]+['numeric_parts_identity']
  req(set(r['axioms'])=={ns+'.'+k for k in keys},'pending axiom inventory')
  for k in keys: req(r['axioms'][ns+'.'+k]==ax(R/(m+'LocalAudit.strict.log'),ns+'.'+k),'pending axiom identity '+k)
  LOCAL_RECEIPTS[m]=sha(rp);local[m]=r
  expected[m]=(L/(m+'.olean')).resolve()
  verify()
  live_check([m],m+'RowLocalResumeLiveClosure')
  fail=R/(m+'Accepted.strict.log')
  err=fail.read_text()
  req(err.count('error:')==1 and 'excessive memory consumption detected' in err and 'Tactic `decide` failed' in err,'unexpected adapter failure')
  req(not any(L.glob(m+'Accepted*.olean*')) and not (A/(m+'AcceptedProductionAudit.lean')).exists() and not (R/(m+'Accepted.json')).exists(),'existing adapter partial stage')
  saved=A/'RowLocalAdapterFailedAttempt_698_006_20261214'
  req(not saved.exists(),'adapter attempt already archived')
  saved.mkdir()
  for f in [fail,rp,S/(m+'Accepted.lean')]: (saved/f.name).write_bytes(f.read_bytes())
  print('REUSE_PENDING_LOCAL_PASS',m,LOCAL_RECEIPTS[m],flush=True)''')
    dest=P/'run_group_facts_698_006_adapter_resume_20261214.py'
    req(not dest.exists(),'existing resume attempt')
    compile(s,str(dest),'exec')
    dest.write_text(s)
    print('ADAPTER_RESUME_PREPARED',sha(dest),flush=True)
if __name__=='__main__':main()
