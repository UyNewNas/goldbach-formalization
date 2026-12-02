#!/usr/bin/env bash
set -euo pipefail
work="$PWD"
mode="${1:?need current or cached}"
base="/workspace/line-b-f044-exact-full87-20261202-Mee06l"
cd "$base"
. ./env.sh
old_path="$base/original-lib:$LEAN_PATH"
export PATH="$F044_LEAN:$PATH"
cd "$work"
mkdir -p old "$mode/lib" "$mode/logs"
python3 - "$base" <<'PY'
import hashlib
import json
from pathlib import Path
import sys

base = Path(sys.argv[1])
for module in json.loads(Path('expected_objects.json').read_text()):
    path = base / 'original-lib' / Path(*module['module'].split('.')).with_suffix('.olean')
    with path.open('rb') as f:
        h = hashlib.file_digest(f,'sha256').hexdigest()
    if h != module['sha256']:
        raise RuntimeError(f"Unexpected original object {module['module']}: {h}")
print('P1_OLD_NINE_OBJECTS_SHA256_MATCH')
PY
export LEAN_PATH="$old_path"
if [[ ! -s old/declarations.json ]]; then
  cd old
  lean -j1 ../AuditReachable.lean
  cd "$work"
fi
python3 - "$base" "$mode" <<'PY'
from pathlib import Path
import sys
source = Path(sys.argv[1]) / 'original-lib/ImbalancedChen'
destination = Path(sys.argv[2]) / 'lib/ImbalancedChen'
for item in source.rglob('*.olean'):
    target = destination / item.relative_to(source)
    if not target.is_symlink() and not target.exists():
        target.parent.mkdir(parents=True,exist_ok=True)
        target.symlink_to(item.resolve())
print('CANDIDATE_LOAD_ROOT', destination, len(list(destination.rglob('*.olean'))))
PY
if [[ "$mode" == current ]]; then
  source_tree=GitSources
  modules=(
    P1HistoricalFifthIndexBridge
    P1HistoricalFifthIndexPartition
    P1OpaqueRowBoundary
    P1HistoricalFifthLicensedOwnerGate
    P1HistoricalFifthGlobalOwnerGate
    P1HistoricalFifthCommonSourceData
    P1HistoricalFifthOriginalByteLiteral
    P1OriginalFifthAdoptedOwnerBank
    P5OriginalFifthPhysicalRange
  )
elif [[ "$mode" == cached ]]; then
  source_tree=CacheSources
  modules=(
    P1HistoricalFifthOriginalByteLiteral
    P1OriginalFifthAdoptedOwnerBank
    P5OriginalFifthPhysicalRange
  )
else
  exit 2
fi
printf 'module\texit_code\tsource_git_blob\tsha256_source\tsha256_olean\n' > "$mode/compilation.tsv"
for m in "${modules[@]}"; do
  cd "$work/$source_tree"
  f="ImbalancedChen/$m.lean"
  output="$work/$mode/lib/ImbalancedChen/$m.fresh.olean"
  receipt="$work/$mode/logs/$m.build.log"
  status=0
  timeout -k 3s 105s lean -j1 -DmaxHeartbeats=5000000 -DmaxRecDepth=100000 -o "$output" "$f" > "$receipt" 2>&1 || status=$?
  source_sha="$(sha256sum "$f" | cut -d' ' -f1)"
  git_blob="$(git hash-object "$f")"
  if [[ "$status" == 0 ]]; then
    object_sha="$(sha256sum "$output" | cut -d' ' -f1)"
    mv -T "$output" "$work/$mode/lib/ImbalancedChen/$m.olean"
  else
    object_sha=''
  fi
  printf '%s\t%s\t%s\t%s\t%s\n' "$m" "$status" "$git_blob" "$source_sha" "$object_sha" >> "$work/$mode/compilation.tsv"
  printf 'COMPILE %s %s\n' "$m" "$status"
  if [[ "$status" != 0 ]]; then head -30 "$receipt"; fi
done
cd "$work/$mode"
export LEAN_PATH="$PWD/lib:$old_path"
lean -j1 ../AuditReachable.lean
