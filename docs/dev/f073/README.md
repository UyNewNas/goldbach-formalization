# F073 full-bank kernel certification

Scope: the 1106 frozen manuscript's actual m800 fourth restoration slab certificate.
This directory separates the deterministic integer witness archive from the Lean
acceptance evidence. Python generation or a successful Python replay is NOT
a proof of any row, logarithm, shape or aggregate.

## Frozen archive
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
on PATH. Run from the repository root:

```sh
python3 docs/dev/f073/gen_f073_full.py --out f073-auto
python3 docs/dev/f073/run_f073_full.py --out f073-auto --state-only
python3 docs/dev/f073/run_f073_full.py --out f073-auto --target bench --jobs 2 --budget 330 --timeout 270
```

The generator uses bounded 128-row subproofs and 32-leaf shape proofs,
preserving the exact source of the five earlier certified shape shards.
A benchmark is not a new production subtotal: the four benchmarks overlap.
After all four benchmarks are independently verified, use the measured
`chosen_chunk` in state.json to regenerate only the production grouping
(`--chunk-size 512|1024|2048|4096`). The first production block imports
the corresponding verified benchmark rather than checking it again.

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
