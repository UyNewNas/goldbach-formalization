# G3 S1 historical replay reuse audit — 2026-12-10

Status: HISTORICAL_REPLAY_MATCHED; ACTUAL_PROVIDER_IMPORT_BLOCKED. No new F closure or full-module acceptance.

Base 74887c074d0185263a2b5c8043a901021f11da1a. P1FifthMiddleNormalizedPointwise.lean blob 9a3d8fa76d1762fb0d0013a84e56bcd7c43962bf. Task 63eec3b48a8b475697020539cbe63801 exited 0 (source/log audit, not Lean). Three historical replay files in /workspace/g3-s1-middle-quadratic-20261209.1qU69R contain verbatim the current source's consecutive Euler normalization and normalized tail-pair theorem bodies; each corresponding log has zero error lines:
- MiddleQuadraticRepair2.lean: SHA256 30ea9b5b38ef9cbe4c7a6576d6fad41f09731fa72567503a9acf584873282e67; repair2.log
- ActualTBridgeRepair.lean: SHA256 af9d38b5a51f2010b064867731f50cab927430cdbcd8821d40e8b5f09ae0b0a9; actual-t-repair.log
- ShellFiniteBudgetRepair2.lean: SHA256 f21437ea97eee778b26c8796ada30adfc14307a747b5b64ba394fa634030688f; finite-budget-repair2.log

All three historical logs print [propext, Classical.choice, Quot.sound] for exists_actualEuler_normalized_logCoordinate_bound, exists_normalizedTailPair_quadratic_bound, exists_actualMinus_normalized_quadratic_bound and exists_eventually_actualMinus_middle_quadratic_bound. Only the first two bodies were tested for exact text equality; complete proof/import provenance and original Lean exit receipts not yet established. Do not count these as newly compiled or independent kernel verified.

Actual Euler consumer replay task 9312a6c90f234acdb6ed758cb0ea82aa exited 1 after 9.163 s; first failure at import: unknown module prefix 'MathlibNt'. Existing ActualSmallEulerNormalization.olean at /workspace/a-f032-s1-ascending-budget-20261206/lib/ImbalancedChen is a symlink to /workspace/g19-runtime/lib/ImbalancedChen/ActualSmallEulerNormalization.olean; observed SHA256 5c59c3c4df5c90f0f502e5a2801abb22b92878fc2e465fabd1c36f55647e130c. F032 VALIDATION/PUBLICATION do not name that provider; no inferred provenance. The exact existing Euler declaration body and logCoordinate definition were fed to lean --stdin with actual module import, no substitute assumptions. Failure precedes proof elaboration. Next indispensable node is locate existing MertensTheorem.olean and compatible MathlibNt search root, audit provenance, rerun same consumer only. Read-only search task b9b399081e2e43afbbd1dd859572dd96 queued. No mutation of G19 or package sources.

Terminal delta: G3/S1 actual Euler consumer | historical two-body match, provider object discovered | before/after: missing verified provider/import provenance and successful actual consumer check; narrowed first concrete failure to MathlibNt import path | new numerical coverage 0; newly closed S1/F formulas 0; no new Lean acceptance. No new math or new proof scope.
