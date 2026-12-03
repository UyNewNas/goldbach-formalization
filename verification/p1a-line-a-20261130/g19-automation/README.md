# G19 unified automated validation lane (experimental, audited components)
The original 13 geometry and moment witness files are the sole numerical inputs.
`g19_generate.py` infers dimensions and row counts, records input SHA256, emits
compact certificates and invokes existing soundness providers. SHA256 is
provenance, not a proved JSON parser equivalence.

`g19_verify.py` runs generation, normal Lean build, independent leanchecker,
axiom audit, per-module receipts, resume by exact hashes, worker memory/timeout
limits, failure isolation, resource-only subdivision and conditional cell/global
aggregation. The four-size benchmark and regression receipts in evidence/ are
the acceptance record; a failed/cancelled attempt is not proof credit. Do not
treat 32+ rows as an accepted production batch unless the receipt says PASS.
Large-cell complete generation/build and clean branch dependency replay remain
unvalidated. Disk and imported overlay resources must be available.

Run in the pinned verification worktree, with the shared Lean sources in
ImbalancedChen/ and the correct existing LEAN_PATH file:
```bash
python3 g19_verify.py --root "$WORK" --lib "$LIB" \
  --lean-path-file "$LEAN_PATH_FILE" --witness-root "$WITNESS_ROOT" \
  --gate-source "$GATE_SOURCE" --cells all --mode full \
  --batch-size 32 --min-batch-size 1 --workers 1 \
  --phase-timeout 120 --worker-memory-mib 18000 --aggregate-memory-mib 22000
```
This is an experimental invocation, not a recommendation that full execution
has already passed. Only independently audited PASS receipts can contribute,
and benchmark/regression proofs do not increase the formalization ledger.
The frozen G19 numerator is the exact sum of all positive original floors;
no strict G19 endpoint can omit a positive row merely by nonnegativity.

## G19 production checkpoint

This branch records **12 of 13 cell endpoints**, **22,318 of 28,918 original
rows**, and **1,458 PASS module receipts**. Cell12's bank and gates passed.
Its LiftBank exhausted the prior 16,000 MiB worker limit. Its 6,600 row
certificates, cell endpoint, and the global endpoint remain open. The
production target is
`ImbalancedChen.G19ProdFullEndpoint.original_endpoint_le_selectedSaving`
with numerator `283388722705335806564439` over `2^96`.

The [checkpoint release](https://github.com/UyNewNas/goldbach-formalization/releases/tag/g19-checkpoint-20261203)
contains six archive parts, about 2.9 GiB in total. The archive carries the
generated source, original witnesses, object files, receipts, and normal and
kernel logs. The checksums below are checked against the branch. Restoration
verifies each accepted source, object, log, and direct import against its
original receipt before rebinding absolute paths.

Use a Linux x86-64 cloud worker with the pinned Lean 4.33.0-rc1 toolchain
(including `leanchecker`) and Mathlib revision
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`. A worker with at least 32 GiB RAM
and 40 GiB free disk after dependency setup has room for the default
single-worker run and its checkpoints.

From the root of a checkout of branch `g19`:

```bash
A=verification/p1a-line-a-20261130/g19-automation
PARTS="$(mktemp -d)"
RUNTIME="$(mktemp -d)"
BASE=https://github.com/UyNewNas/goldbach-formalization/releases/download/g19-checkpoint-20261203
while read -r checksum part; do
    curl --fail --location --retry 3 "$BASE/$part" --output "$PARTS/$part" || exit
done < "$A/G19_CHECKPOINT_SHA256SUMS"
(cd "$PARTS" && sha256sum -c "$OLDPWD/$A/G19_CHECKPOINT_SHA256SUMS") || exit
(set -o pipefail; cat "$PARTS"/g19-checkpoint.tar.zst.part* | zstd -dc | tar -xf - -C "$RUNTIME") || exit

# Use a configured Lake dependency cache (lake exe cache get), or pass
# --lean-path-file /path/to/pinned-lean-path for a preconfigured cloud image.
python3 "$A/g19_restore_checkpoint.py" --root "$RUNTIME" || exit
"$A/run-production.sh" "$RUNTIME"
```

On rerun, use the same runtime. The runner resumes from exact passing receipts
and rechecks the remaining modules through Lean, independent `leanchecker`,
and the axiom audit. The final result appears in
`g19-validation/production-full-summary.json` inside the runtime. If the
worker needs a different memory budget, set `G19_WORKER_MEMORY_MIB` before
running the script. The default is 25,000 MiB.
