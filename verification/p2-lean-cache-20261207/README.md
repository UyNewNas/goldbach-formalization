# P2 Lean cache backup · 2026-12-07

This snapshot preserves the original object import environments for the three
P0 roots and the named WholeCell and Computed roots. The supplementary streams
preserve additional source-matched F038–F045 providers with a complete local
import trace. Each context has its own ordered `LEAN_PATH`. The archives retain
the loaded path for each module and the content of the file it resolved to.

The complete streams cover 42 contexts and 129 Git parts. The three P0 roots
are `p0-f041`, `p0-singleton` and `p0-joint`. The F041 import trace includes
all 345 project modules in the acceptance graph. Public source bindings
are packaged for 314 of those modules.

The archive includes the original `.olean` files, available companion
`.ilean`, `.olean.private`, `.olean.server`, `.ir` and trace files, and
source and evidence files whose bytes match the pinned GitHub tree.
The manifest identifies source bindings that remain outside the archive.
Lean is pinned to `leanprover/lean4:v4.33.0-rc1` and Mathlib is pinned to
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.

The historical P0 terminal builds emitted `.olean` files. Their newly generated
`.ilean` files are in `regenerated-ilean/`, with separate provenance in
`regenerated-p0-ilean.json`.

`incomplete-f044/` preserves three recovered F044 object files separately.
The historical P1 dependencies needed to replay that context remain missing.
The list of other incomplete candidates is in `incomplete-contexts.json`.

## Restore and verify

```sh
git clone --filter=blob:none --no-checkout --depth 1 \
  --branch codex/p2-lean-cache-20261207 \
  https://github.com/UyNewNas/goldbach-formalization.git p2-cache
git -C p2-cache show HEAD:verification/p2-lean-cache-20261207/restore.py > restore.py
git -C p2-cache show HEAD:verification/p2-lean-cache-20261207/INDEX.json > INDEX.json
python3 restore.py --repo p2-cache --index INDEX.json --into ./p2-restored
export LEAN_PATH="$(python3 restore.py --index INDEX.json --into ./p2-restored --lean-path p0-f041)"
```

The restore script checks every compressed Git blob and every archived file.
Run it without `--into` to verify as a stream. Use the exact Lean toolchain
for imports and replay. The snapshot directory should have enough space for
the extracted objects, including companion files. The archived hard links
require extraction onto a single filesystem.

The complete dependency closure here means the module import closure resolved
by Lean in each recorded context. The historical counts for F041 refer to
reachable project declarations. The manifest and closure traces are stored
inside the archive streams as `metadata/*`.
