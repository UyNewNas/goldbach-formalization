#!/usr/bin/env bash
# F041 M.pde only. No historical object or other worktree is modified.
# Usage: NATIVE_ROOT=/abs/validated/native/lib MATHLIB_PATH=... \
#   bash replay-native-chart.sh /abs/candidate-source-dir /abs/new-output-dir
# Optional: DESCEND_ROOT, MOBIUS_ROOT, CONFORMAL_ROOT, TRANSFER_ROOT,
# PARENT_PATH (colon-separated validated dependency roots), KERNEL=1.
set -euo pipefail
SRC=$(realpath "${1:?candidate source directory required}")
OUT=$(realpath -m "${2:?new output directory required}")
: "${NATIVE_ROOT:?explicit native object root required}"
: "${MATHLIB_PATH:?explicit Mathlib and package object paths required}"
DESCEND_ROOT=${DESCEND_ROOT:-/workspace/f041-v4-M-descend-20261213.SuC4dy}
MOBIUS_ROOT=${MOBIUS_ROOT:-/workspace/f041-v4-M-mobius-fix2-20261213.iJafW6}
CONFORMAL_ROOT=${CONFORMAL_ROOT:-/workspace/f041-v4-M-conformal-20261213.LobDnU}
TRANSFER_ROOT=${TRANSFER_ROOT:-$CONFORMAL_ROOT/actual-transfer-v4}
PARENT_PATH=${PARENT_PATH:-}
KERNEL=${KERNEL:-0}
check() {
  printf '%s  %s\n' "$1" "$2" | sha256sum -c -
}
# Stop on missing or wrong objects, including broken symlink aliases.
check 562ec60a72b95502ba2b9e71e3ec9c561743a28979c78642c19669f8dc69f715 "$NATIVE_ROOT/ImbalancedChen/Part3ActualMaassFourierODE.olean"
check 02fb5bd689fb9db952f0f232a11e357640017794e28fa04603a060c78114518e "$NATIVE_ROOT/ImbalancedChen/Part3CanonicalHighStripRawEnergy.olean"
for m in Part3NormalizedCuspHighTailMeasure Part3Gamma0GeneralCuspUnitPeriod Part3ActualQuotientMaassPeriod Part3Gamma0QuotientConullTransport; do
  test -s "$NATIVE_ROOT/ImbalancedChen/$m.olean" || { echo "BLOCKED missing native $m" >&2; exit 4; }
  sha256sum "$NATIVE_ROOT/ImbalancedChen/$m.olean"
done
check c6ba4bfe41d6a5677f853fab1fa6404395c1d82830eaa636f03fd7ee3197be36 "$DESCEND_ROOT/V4MaassDescend.olean"
check 9365fe54fc3ffaf3ed17251419a47d273f9436da21e1066a7d23cb076f2b88c4 "$MOBIUS_ROOT/V4MaassMobiusFactor.olean"
check 6c5818ff13b810917a0299ab4214968b51fdb554ee8d4efae94a1636fd399005 "$CONFORMAL_ROOT/V4MaassConformalChain.olean"
check e8cc9a383304629f93db68e249e2ed450d2e8f87475e7553c2f8d24b59102081 "$TRANSFER_ROOT/V4MaassActualTransfer.olean"
lean --version | tee /dev/stderr | grep -F '62eed1db' >/dev/null
# Fresh directory: do not accidentally accept earlier failed .olean outputs.
mkdir "$OUT"
cd "$OUT"
export LEAN_PATH="$OUT:$MATHLIB_PATH:$NATIVE_ROOT:$DESCEND_ROOT:$MOBIUS_ROOT:$CONFORMAL_ROOT:$TRANSFER_ROOT${PARENT_PATH:+:$PARENT_PATH}"
printf '%s\n' "$LEAN_PATH" > lean-path.txt
mods=(V4MaassNativeChart V4MaassChartLaplacian V4MaassNativePDE V4MaassNativeConsumer)
for mod in "${mods[@]}"; do
  cp "$SRC/$mod.lean" .
  sha256sum "$mod.lean" | tee "$mod.source.sha256"
  lean -j1 -DwarningAsError=true -o "$mod.olean" -i "$mod.ilean" "$mod.lean" 2>&1 | tee "$mod.strict.log"
  # These files print named theorem axiom audits. No forbidden admitted axiom.
  if grep -Eq 'sorryAx|native_decide|ofReduceBool' "$mod.strict.log"; then
    echo "BLOCKED forbidden proof dependency $mod" >&2; exit 5
  fi
  sha256sum "$mod.olean" "$mod.ilean" "$mod.strict.log" | tee "$mod.strict.sha256"
done
if [ "$KERNEL" = 1 ]; then
  for mod in "${mods[@]}"; do
    leanchecker --verbose "$mod" 2>&1 | tee "$mod.kernel.log"
    sha256sum "$mod.kernel.log"
  done
  echo "LOCAL_STRICT_AND_KERNEL_PASS; NOT F041 SIGNATURE CLOSURE"
else
  echo "LOCAL_STRICT_PASS; KERNEL_PENDING; NOT F041 SIGNATURE CLOSURE"
fi
