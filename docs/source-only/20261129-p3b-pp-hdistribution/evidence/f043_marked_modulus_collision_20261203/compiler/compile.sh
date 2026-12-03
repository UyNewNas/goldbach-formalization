#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$(pwd)/lib:$(cat lean_path.txt)"
export PATH="/workspace/toolchains/lean-4.33.0-rc1-linux/bin:$PATH"
for unit in P5RoughSquareWeightedBudget P5RoughSquarePowerPayment P3BMarkedModulusCollision
do
    lean -j1 -DwarningAsError=true -o "lib/ImbalancedChen/$unit.olean" "ImbalancedChen/$unit.lean"
done
