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
