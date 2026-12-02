import hashlib
import json
from pathlib import Path
def read(path):
    return json.loads(path.read_text())
old = Path('../old')
new = Path('.')
summary = {}
for key in ('index_reached_exact','full_module_aware_graph'):
    a,b = [read(s/(key+'.json')) for s in (old,new)]
    a,b = ((a.get('nodes'),b.get('nodes')) if isinstance(a,dict) else (a,b))
    a,b = [{d['name']:d for d in seq} for seq in (a,b)]
    diff = {'old_count':len(a),'fresh_count':len(b),
            'names_old_only':sorted(a.keys()-b.keys()),'names_fresh_only':sorted(b.keys()-a.keys()),
            'common_values_or_edges_changed':sorted(d for d in a.keys()&b.keys() if a[d]!=b[d])}
    if key == 'full_module_aware_graph':
        x,y = [{d['module'] for d in m.values()} for m in (a,b)]
        diff['old_modules']=len(x)
        diff['fresh_modules']=len(y)
        diff['old_modules_only']=sorted(x-y)
        diff['fresh_modules_only']=sorted(y-x)
    else:
        diff['matching_type_and_value'] = sum(a[d]==b[d] for d in a.keys()&b.keys())
    summary[key]=diff
Path('exact_scope_comparison.json').write_text(json.dumps(summary,indent=2)+'\n')
print('MODULE_AWARE_COMPARISON',json.dumps(summary))
print('SCOPE_COMPARISON_SHA256', hashlib.sha256(Path('exact_scope_comparison.json').read_bytes()).hexdigest())
