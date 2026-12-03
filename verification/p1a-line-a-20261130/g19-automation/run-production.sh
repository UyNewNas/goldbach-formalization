#!/usr/bin/env bash
set -euo pipefail

if (($# < 1)); then
    echo "Usage: $0 RUNTIME [g19_prod_verify.py options]" >&2
    exit 2
fi
runtime=$(realpath "$1")
shift
script_dir=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$(git -C "$script_dir" rev-parse --show-toplevel)"

if command -v elan >/dev/null; then
    export PATH="$(dirname "$(elan which lean)"):$PATH"
fi
export PYTHONDONTWRITEBYTECODE=1

exec 9>"$runtime/production.lock"
if ! flock -n 9; then
    echo "A G19 production verifier already holds the runtime lock." >&2
    exit 75
fi

workers=${G19_WORKERS:-1}
memory=${G19_WORKER_MEMORY_MIB:-25000}
log="$runtime/g19-validation/production-resume-$(date -u +%Y%m%dT%H%M%SZ).log"
python3 -u "$script_dir/g19_prod_verify.py" \
    --root "$runtime" --lib "$runtime/lib" \
    --lean-path-file "$runtime/lean-path.txt" --witness-root "$runtime/witnesses" \
    --gate-source "$runtime/ImbalancedChen/OriginalAscendingThirteenLiteralAffineRows.lean" \
    --mode full --cells 12,6,1,3,2,4,7,8,9,10,11,0,5 \
    --batch-size 16 --min-batch-size 4 --workers "$workers" \
    --phase-timeout 7200 --worker-memory-mib "$memory" \
    --aggregate-memory-mib "$((workers * memory + 1500))" --min-free-mib 8192 \
    "$@" 2>&1 | tee "$log"
