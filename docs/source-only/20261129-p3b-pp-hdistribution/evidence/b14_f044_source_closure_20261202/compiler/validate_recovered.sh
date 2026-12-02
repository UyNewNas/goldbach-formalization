#!/usr/bin/env bash
set -euo pipefail
work="$PWD"
base="/workspace/line-b-f044-exact-full87-20261202-Mee06l"
cd "$base"
. ./env.sh
old_path="$base/original-lib:$LEAN_PATH"
export PATH="$F044_LEAN:$PATH"
cd "$work"
mkdir -p recovered/lib
python3 - "$base" <<'PY'
import csv
from pathlib import Path
import sys
root = Path(sys.argv[1])
baseline = root / 'original-lib/ImbalancedChen'
project = Path('recovered/lib/ImbalancedChen')
for item in baseline.rglob('*.olean'):
    path = project / item.relative_to(baseline)
    path.parent.mkdir(parents=True, exist_ok=True)
    if not path.exists() and not path.is_symlink():
        path.symlink_to(item.resolve())
seen = set()
for version in ('current','cached'):
    with (Path(version) / 'compilation.tsv').open() as f:
        for row in csv.DictReader(f, delimiter='\t'):
            module = row['module']
            if row['exit_code'] != '0':
                continue
            assert module not in seen
            seen.add(module)
            source = Path(version) / 'lib/ImbalancedChen' / (module + '.olean')
            assert source.is_file() and not source.is_symlink()
            path = project / source.name
            path.unlink()
            path.symlink_to(source.resolve())
            print('REBUILT_INPUT', module, row['source_git_blob'], row['sha256_olean'])
assert len(seen) == 9, seen
PY
cd recovered
mkdir -p ImbalancedChen
cp "$base"/ImbalancedChen/P3BOriginalFull87CoprimeMeanCorrection.lean ImbalancedChen/
cp "$base"/AuditOriginalFull87.lean "$base"/AuditOriginalGraph.lean .
export LEAN_PATH="$PWD/lib:$old_path"
printf '%s\n' "$LEAN_PATH" > ordered_lean_path.txt
sha256sum ImbalancedChen/P3BOriginalFull87CoprimeMeanCorrection.lean
lean -j1 -DmaxRecDepth=100000 -DmaxHeartbeats=6000000 \
  -o lib/ImbalancedChen/P3BOriginalFull87CoprimeMeanCorrection.fresh.olean ImbalancedChen/P3BOriginalFull87CoprimeMeanCorrection.lean
mv -T lib/ImbalancedChen/P3BOriginalFull87CoprimeMeanCorrection.fresh.olean \
  lib/ImbalancedChen/P3BOriginalFull87CoprimeMeanCorrection.olean
lean -j1 AuditOriginalFull87.lean
leanchecker --verbose ImbalancedChen.P3BOriginalFull87CoprimeMeanCorrection
lean -j1 AuditOriginalGraph.lean
sha256sum lib/ImbalancedChen/P3BOriginalFull87CoprimeMeanCorrection.olean original_full87_declaration_graph.json ordered_lean_path.txt
python3 - "$base" <<'PY'
import hashlib
import json
from pathlib import Path
import sys
base = Path(sys.argv[1])
old_graph = json.loads((base / 'original_full87_declaration_graph.json').read_text())
new_graph = json.loads(Path('original_full87_declaration_graph.json').read_text())
old = {d['name']: d for d in old_graph['nodes']}
new = {d['name']: d for d in new_graph['nodes']}
old_mod = {d['module'] for d in old.values()}
new_mod = {d['module'] for d in new.values()}
summary = {'modules': len(new_mod), 'declarations': len(new),
           'modules_old_only': sorted(old_mod-new_mod),
           'modules_new_only': sorted(new_mod-old_mod),
           'declarations_old_only': sorted(old.keys()-new.keys()),
           'declarations_new_only': sorted(new.keys()-old.keys())}
Path('graph_delta.json').write_text(json.dumps(summary,indent=2)+'\n')
print('GRAPH_DELTA', json.dumps(summary))
PY
