# B12 conductor-band increment

This is an incremental proof-object archive, not a complete dependency cache.
It contains three new production modules, one private original-upper application
check, their eight real `.olean`/`.ilean` objects, exact Lean sources, strict and
kernel records, the complete project type/value dependency graph, and scripts.

The proved region is the original actual `D_N < q <= floor(N^(3/5))` with
`R_N < conductor <= D_N`, where `R_N=floor(log(N)^2097178)` and
`D_N=floor(N^(191/384))`. The original `Above(D_N,D_N)` tail is still an obligation.
Complete F043, hAbove, hUpper, and S1 remain OPEN. No new ClassicalInputs field
or external assumption is introduced. Frozen 1106 formulas and S2 are unchanged.

## Required existing environment

- Lean 4.33.0-rc1, commit `62eed1db4d67327ec8120be05f1a1b0847d74561`.
- Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.
- Goldbach base `09b97db5764ade1246bfb77206baa1b124760958` plus the already
  accepted original B dependency cache.
- Source base `ead08c28c185b084dcbcfd9cca98b75ddb857b42` on
  `codex/line-b-m001-actual-s1-20261201`.

`source-object-manifest.json` pins all four new sources and eight new objects.
`REUSE_SOURCE_BINDINGS.json` binds the unchanged old source modules.
`accepted-object-matches.json` records the 40 reused objects checked against
their prior accepted manifests. Prior increments are named and hashed in the
manifest; they do not by themselves replace the full unchanged dependency cache.
The recorded absolute paths describe the actual verification environment.

## Restore without rebuilding

Write a file containing the colon-separated paths of the unchanged accepted
dependency cache in its original order. Adjust those paths if the cache was
relocated. Extract `restore_increment.py` from the ZIP, then run:

```sh
python3 restore_increment.py f043-conductor-band-20261208.zip /path/to/new-directory /path/to/old-lean-path.txt /opt/lean/bin/lean
```

The destination must not exist. The script checks ZIP integrity and every
payload SHA256, extracts all eight new objects as real files, then creates only
missing aliases for unchanged ImbalancedChen imports. It places the extracted
object directory first and strictly imports the original upper application.
It writes `restore-record.json` and `restore-import.log` in the destination.
Any already absent component of the original path is preserved and recorded,
as Lean itself permits; the strict import is the test that required imports
remain available. In the measured old path, 18 of 19 components existed.
No full library rebuild is performed.

The original acceptance consisted of strict elaboration of four targets,
independent `leanchecker` replay of each, and type/value traversal of the private
original-upper consumer: 97,347 declarations, zero unresolved references,
only `propext`, `Classical.choice`, and `Quot.sound`. It was not a fresh build
or an independent replay of all 604 modules reached by the audit.

`archive-summary.json` and the measured fresh-directory restoration record are
published beside this archive in the branch evidence directory. The archive
cannot contain its own final hash. Release-upload status is reported separately;
a successful local restoration alone is not a Release-upload receipt.
