#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$(pwd)/lib:$(cat lean_path.txt)"
export PATH="/workspace/toolchains/lean-4.33.0-rc1-linux/bin:$PATH"
name=P3BM001ActualSquareE2W4B15OppositeMaassTrace
lean -j1 -DwarningAsError=true -o "lib/ImbalancedChen/$name.olean" "ImbalancedChen/$name.lean"
