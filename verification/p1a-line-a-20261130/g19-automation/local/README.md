# G19 local source/data bootstrap

Pinned to source commit 389faa6e. Verifies all 252 source modules and 26 original
witness files, builds an isolated runtime and a local LEAN_PATH. This stage
does not compile project modules or credit proof progress.

Run from the dedicated WSL worktree after installing the pinned toolchain and Mathlib cache:

    export PATH="$HOME/.elan/bin:$PATH"
    cd ~/workspace/goldbach-line-a
    A=verification/p1a-line-a-20261130/g19-automation/local
    python3 "$A/g19_local_setup.py" --repo "$PWD" --runtime "$HOME/workspace/g19-runtime"

The cloud object cache is a separate package. Do not treat cloud receipts or
source/data checks as fresh local compilation.
