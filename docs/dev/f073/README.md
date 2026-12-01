# F073 full-bank kernel certification

Scope: the 1106 frozen manuscript's actual m800 fourth restoration slab certificate.
This directory separates the deterministic integer witness archive from the Lean
acceptance evidence. Python generation or a successful Python replay is NOT
a proof of any row, logarithm, shape or aggregate.

## Accepted full-bank result (2026-12-01)

The pinned run accepted all 98,668 canonical IDs, all 49 production blocks,
and both exact Final declarations, with zero pending IDs. Final strict
compilation exited 0 in 25.103 seconds; independent leanchecker exited 0 in
27.530 seconds. The archive contains 121 valid receipts and the complete
119-module required closure. F072, F075 and F043 remain separate open obligations.
See [the acceptance report](20261201-full-result.md),
[the exact Final source](checkpoints/Final.lean), and
[the full evidence archive](checkpoints/20261201-fullbank-final.json).

## Frozen archive

The manuscript is frozen at
`chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`,
`paper/release-20261106/en/numerical-appendix.tex`,
`num:restoration-integral`. It specifies 98,668 boxes and 789,344 layers
(eight per box). The resulting restoration term enters the Chen functional
once, with coefficient `1/4`; the integer target divided by `2^80` is the
literal `slantedRestoration` in `P5OriginalCoefficientArithmetic.lean`.

- 98,668 unique packed grid codes, sorted in physical coordinate order; row IDs
  are 1..98,668. `data/ids.tsv.gz` contains each code and a legacy flag.
- `data/remaining_ids.initial.txt.gz` is the initial difference from the
  640 previously certified codes, not a cursor. 98,028 initially remain.
- `data/log.tsv.gz` contains all 43,157 distinct (a,b,L) witnesses and their
  global shard index. The first shard imports the existing 1,529-key proof.
- `data/cdf.tsv.gz` contains the 555 exact CDF witnesses, already certified
  by `globalRestoreCDF_check` in P5OriginalRestoreGlobalCDF.lean.
- `manifest.json` locks the uncompressed SHA-256 hashes of all generated
  archive files, source-provider hashes and exact numerator. The archive
  contains 11,743 shared prequotient shapes; `shape.tsv` and `archive.tsv`
  are generated deterministically by the generator.

## Run in the pinned Lean environment
Use Lean 4.33.0-rc1 and Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1,
with the actual compiled C proof providers on LEAN_PATH and leanchecker
on PATH. Preserve the dependency search-path order used by the accepted build.
In particular, append the project provider library **after** the pinned Mathlib
package paths; the project provider directory also contains a partial `Mathlib/`
namespace and must not shadow the actual Mathlib root. On the existing P1 worker:

```sh
cd /workspace/mainline-c-starts-beta-20261130
export LEAN_PATH="$LEAN_PATH:$PWD/lib"
# The worker stores gen_f073_full.py, run_f073_full.py and f073_preflight.py
# together in this directory (it is not a Git checkout).
python3 run_f073_full.py --out f073-auto --state-only --lean-memory 10000
python3 run_f073_full.py --out f073-auto --target all --jobs 2 \
  --budget 2700 --timeout 420 --lean-memory 10000
```

Use a 3600-second external job limit: the start budget must leave room for both
compile and replay timeouts (up to `2 * --timeout`) plus recovery overhead.
`CHECKPOINT` may exit 0 after the start budget is spent; acceptance requires
`final_kernel_verified: true`, `status: COMPLETE`, and zero pending IDs.
A separate read-only import preflight on 2026-12-01 confirmed the exact four
external provider objects resolve to the hashes used by existing receipts.
Do not run two schedulers concurrently against the same output directory.

For a clean reconstruction, run from the repository root:

```sh
python3 docs/dev/f073/gen_f073_full.py --out f073-auto
python3 docs/dev/f073/run_f073_full.py --out f073-auto --state-only
python3 docs/dev/f073/run_f073_full.py --out f073-auto --target bench --jobs 2 --budget 330 --timeout 270
```

The generator uses bounded 128-row subproofs and 32-leaf shape proofs,
preserving the exact source of the five earlier certified shape shards.
A benchmark is not a new production subtotal: the four benchmarks overlap.
A failed or timed-out benchmark is a measured feasibility result, never a
verified proof. The recorded 4096-row attempt exceeded 540 seconds during
compilation; its replay did not run. The 2048-row configuration was the fastest
completed benchmark (9.58815 new rows/second, compilation plus replay) and is the
existing production grouping. Keep that grouping when resuming accepted blocks;
`chosen_chunk` remains null while any benchmark lacks a verified receipt.
This is the best completed configuration, not a universal optimum.

For a fresh run with four accepted benchmarks, use the measured `chosen_chunk`
to regenerate only the production grouping (`--chunk-size
512|1024|2048|4096`). The first production block imports the corresponding
verified benchmark rather than checking it again.

```sh
# Set CHUNK to the measured chosen_chunk, not an unverified estimate.
python3 docs/dev/f073/gen_f073_full.py --out f073-auto --chunk-size "$CHUNK"
python3 docs/dev/f073/run_f073_full.py --out f073-auto --target all --jobs 2 --budget 330 --timeout 270
```

The runner schedules a dependency DAG with at most two workers by default.
It accepts only strict compiler exit 0, expected axiom audit and independent
leanchecker exit 0. Receipts are bound to the exact generated source,
provider olean/toolchain fingerprints, dependency receipts and output olean
hash. Failed or interrupted builds do not produce verified receipts.
Re-running uses matching receipts; changing production grouping invalidates
only changed modules and their dependents. Coverage is recomputed from the
canonical ID set minus the union of verified production blocks and legacy
IDs; overlapping benchmark receipts do not increase coverage.

## Acceptance boundary
The intended final Lean module is ImbalancedChen.F073Auto.Final, with
`sourceRestoreTotal_bound : 5900940623085383187303 ≤ sourceRestoreTotal`
and the actual integral bound obtained by `sourceRestoreTotal_sound`.
The generated source of Final is a candidate until compiled, audited,
and independently replayed. No full F073 closure may be claimed from
the manifest, Python total, a benchmark, or a sum of separate unverified
lower bounds. Keep F072 W license, F075 physical coefficient/rounding
and F043 same-rho obligations separate from the numeric DAG.

The generated proof sources and build receipts remain in f073-auto on
the persistent compiler; the committed generator, runner and frozen data
allow reconstruction. A restored compiler must independently check any
module for which it lacks matching verified receipts and oleans.

## Archive the final evidence

`export_f073_final.py` packages existing evidence after the numerical runner
job has exited. Deploy it beside the worker's runner and `f073_preflight.py`,
then preserve the same dependency search-path order:

```sh
cd /workspace/mainline-c-starts-beta-20261130
export LEAN_PATH="$LEAN_PATH:$PWD/lib"
python3 export_f073_final.py
```

The default root is `/workspace/mainline-c-starts-beta-20261130`. The exporter
requires the accepted baseline
`12f25708eb6244c59e0370fda2f2f927a21f5b8160d72595de5ccb4e20bbed66`;
it refuses to rebind old receipts to a different environment. It validates the
119-module Final dependency closure and includes any additional valid benchmark
receipts. Bench512 and Bench1024 never add coverage, and the unsuccessful
Bench4096 benchmark is not a prerequisite for the complete numerical bound.

Export requires a valid Final receipt, matching complete state, exactly 98,668
distinct covered IDs, no pending or duplicated production IDs, and the exact
numerator `5900940623085383187303`. The archive contains manifest/plan/state,
valid receipts, module source/object hashes, the Final source and compile/replay
logs, tool and four external-provider fingerprints, and the set-coverage check.
The original data, receipts, state and proof objects are read only.

On successful validation it writes
`f073-auto/export/f073-final-evidence.json.gz` and
`f073-auto/export/f073-final-evidence.json.gz.b64`. Its stdout reports lengths
and SHA-256 hashes. Read the base64 file in offset-based pages, concatenate and
decode them, then check the gzip hash and the decompressed JSON hash; large
`.olean` files are not exported.

The exporter does not compile or replay a proof. It runs only `lean --version`
to reconstruct the unchanged tool fingerprint. Python validates archive
integrity, not mathematical truth; compilation and independent kernel replay
remain the existing accepted receipts. This is not a complete transitive audit
of external imports. Preparing the exporter does not establish that Final has
passed; the numerical target remains open until its actual acceptance gates pass.
