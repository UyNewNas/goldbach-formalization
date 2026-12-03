#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$(pwd)/lib:$(cat lean_path.txt)"
export PATH="/workspace/toolchains/lean-4.33.0-rc1-linux/bin:$PATH"
for module in P3BM001ActualSquareE2W4RegularFiniteLoss P3BM001ActualSquareE2W4NativeClassicalLosses; do
  lean -j1 -DwarningAsError=true -o "lib/ImbalancedChen/$module.olean" "ImbalancedChen/$module.lean"
done
