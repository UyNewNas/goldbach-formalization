#!/usr/bin/env bash
set -euo pipefail
base="/workspace/line-b-f044-exact-full87-20261202-Mee06l"
work="$PWD"
cd "$base"
. ./env.sh
old_path="$base/original-lib:$LEAN_PATH"
export PATH="$F044_LEAN:$PATH"
cd "$work"
archive_source='/workspace/p1-complete-proof/20261128-p15-saved-sixth-archive'
python3 - "$archive_source" "$base" <<'PY'
import hashlib
import json
from pathlib import Path
from sys import argv
root, base = map(Path,argv[1:])
decision = json.loads((root/'ACCEPTED_ATTEMPT.json').read_text())
assert decision['attempt'] == 'formal-00004'
passdir = root/decision['attempt']
accepted = json.loads((passdir/'VALIDATION_RESULTS.json').read_text())
objects = json.loads((passdir/'OUTPUTS_AFTER_NORMAL.json').read_text())
item = next(x for x in objects if x['path'].endswith('/P4AOriginalSavedSixthArchive.olean'))
with (base/'original-lib/ImbalancedChen/P4AOriginalSavedSixthArchive.olean').open('rb') as f:
    loaded_sha = hashlib.file_digest(f, 'sha256').hexdigest()
old_src = Path(accepted['source']['path'])
source_sha = hashlib.sha256(old_src.read_bytes()).hexdigest()
assert item['sha256'] == loaded_sha and item['bytes'] == 591578344
assert source_sha == accepted['source']['sha256'] == decision['source_sha256']
assert all(accepted[k]['exit_code']==0 for k in ('normal','kernel','audit'))
print('SIXTH_SOURCE_TO_EXACT_OBJECT', source_sha, loaded_sha)
snapshot = {k:accepted[k] for k in ('status','module','source','normal','kernel','audit','axioms')}
snapshot['matched_historical_output'] = item
snapshot['loaded_object_sha256'] = loaded_sha
Path('historical_sixth_binding.json').write_text(json.dumps(snapshot,indent=2)+'\n')
PY
m=P1HistoricalFifthTypedArchiveShape
sha256sum "$base/original-lib/ImbalancedChen/$m.olean"
mkdir -p scope-final/lib/ImbalancedChen
python3 - <<'PY'
from pathlib import Path
old = Path('recovered/lib/ImbalancedChen')
new = Path('scope-final/lib/ImbalancedChen')
for src in old.rglob('*.olean'):
    q = new/src.relative_to(old)
    q.parent.mkdir(parents=True,exist_ok=True)
    if not q.is_symlink() and not q.is_file():
        q.symlink_to(src.resolve())
f = Path('index-exact/lib/ImbalancedChen/P1HistoricalFifthIndexBridge.olean')
g = new/f.name
if g.is_symlink():
    g.unlink()
g.symlink_to(f.resolve())
PY
cd "$work/CacheSources"
export LEAN_PATH="$old_path"
f="ImbalancedChen/$m.lean"
target="$work/scope-final/lib/ImbalancedChen"
git hash-object "$f"
sha256sum "$f"
lean -j1 -DmaxRecDepth=100000 -DmaxHeartbeats=8000000 -o "$target/$m.fresh.olean" "$f"
sha256sum "$target/$m.fresh.olean"
mv -T "$target/$m.fresh.olean" "$target/$m.olean"
printf 'TYPED_ARCHIVE_SHAPE_RECOMPILED\n'
cd "$work/old"
lean -j1 ../AuditModuleReach.lean
cd "$work/scope-final"
mkdir -p ImbalancedChen
cp "$base"/ImbalancedChen/P3BOriginalFull87CoprimeMeanCorrection.lean ImbalancedChen/
cp "$base"/AuditOriginalFull87.lean .
export LEAN_PATH="$PWD/lib:$old_path"
lean -j1 -DmaxRecDepth=100000 -DmaxHeartbeats=6000000 \
  -o lib/ImbalancedChen/P3BOriginalFull87CoprimeMeanCorrection.fresh.olean ImbalancedChen/P3BOriginalFull87CoprimeMeanCorrection.lean
mv -T lib/ImbalancedChen/P3BOriginalFull87CoprimeMeanCorrection.fresh.olean \
  lib/ImbalancedChen/P3BOriginalFull87CoprimeMeanCorrection.olean
lean -j1 AuditOriginalFull87.lean
leanchecker --verbose ImbalancedChen.P3BOriginalFull87CoprimeMeanCorrection
lean -j1 ../AuditModuleReach.lean
sha256sum ../old/full_module_aware_graph.json full_module_aware_graph.json lib/ImbalancedChen/P3BOriginalFull87CoprimeMeanCorrection.olean
python3 - <<'PY'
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
PY
