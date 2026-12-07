# S1 P2 cache migration: exact historical P0 kernel replay on WSL — 2026-12-07

Scope: existing F041/F043 Phase I b=3/4 suppliers; baseline ba8e47b42ab9443e5c5c96f00609eafdef96b2cc. User restored the published backup `codex/p2-lean-cache-20261207@4d5633b91d51501eac7786fa6141558392eaf86b` to WSL. No P2 service call, production proof edits, new mathematical declarations, or A/C/G19/S2 modifications. No new formula closures.

## Exact recovery and validation

Backup restored at /workspace/p2-migration-20261207/restored. INDEX.json and restore.py Git blobs matched 2066b2361c0ddd3d7356e48bb5ac7923d5961213 and 7437ef00ccd3e32256b98ae7b0b78f7f996de7ff respectively (task 3c4ab2d85fdc42128aa816e0033e9543 exit 0). Toolchain Lean 4.33.0-rc1 commit 62eed1db4d67327ec8120be05f1a1b0847d74561. Replayed all three P0 contexts in their original ordered LEAN_PATH; verified every recorded .olean selected path and SHA256, including pinned local standard library against archive bytes/manifest. The original p31-isolated-dependencies-20261127/goldbach/.lake/build/lib/lean search directory is absent but no recorded object resolves there. No object namespace overlay changed.

| Context | Root | Selected import objects | Kernel seconds | Root SHA256 |
|---|---|---:|---:|---|
| p0-f041 | ImbalancedChen.P3BM001ActualMediumClassicalSpectralReturn | 11761 | 49.30 | da047ccf16dd9e22ee03547b94886417b586e2186e760cba720e8081c9cf1770 |
| p0-singleton | ImbalancedChen.P3BActualP1SignedSingletonPP | 12867 | 15.59 | 54985a7d8b51f028a4e5c1475b939d9fdb1e0255f3afffbba108133fddc9e427 |
| p0-joint | ImbalancedChen.P3BActualP1JointUpperPaid | 12868 | 4.48 | bdd4fe81bde4e07e83294206b95dfbb2c17b63416c2a4e967c35ee3867658078 |

Task e2cd19d1afb6425490e8fe5ef216b905 exit 0. Each independent `leanchecker --verbose <module>` exit 0. Root import inventories are not mathematical declaration counts. Per-context resolved JSON with selected object path, hash and imports, LEAN_PATH and kernel logs retained in /workspace/p2-migration-20261207/p0-replay-20261207. The actual binary backup remains on the user's Git branch and restored WSL; no duplicate Release upload attempted.

## Compatibility cut

Task 16608e8ba7974e4a9726d6536551d0c4 exit 0 compared 46 local checkpoint modules against historic import trace hashes:
- F041: 7 matching, 0 different, 39 not imported.
- Singleton and Joint: 27 matching, 18 different, 1 not imported each.
- p1-endpoints: 16 matching, 17 different, 13 not imported.
- F041 vs Singleton: 11761 common module names, one different object (MathlibNt.SieveTheory.Liu.Weights.LiuWeight). Singleton vs Joint: 12867 common, ten different objects. Keep historical environments separate, not a union of module paths. No proof-value equivalence inferred from source similarity or unequal object hashes.

The complete F041 import trace includes 535 ImbalancedChen modules, 489 with published source records and 46 without; historical 345 actual declaration-reachable project modules and 314/345 source-bound remain a distinct prior audited scope. Singleton and Joint import traces have 1004 and 1005 project modules, respectively 634 and 635 published source records, 370 without each. These are import inventory counts, not new actual root declaration DAG results.

Task c93da87d402a4e348e163fab5bd1bfd5 exit 0: retained moving FineEndpoints missing-import traversal now has 402 local absent objects; 99 appear by module name in restored contexts, leaving 303 not found in that archive's context inventories. The four immediate moving upper/long/factor support/fine endpoint modules are not found. Candidate objects not merged or accepted just on name. No broad historical feedback-chain rebuild.

## Unresolved elaborator runtime gate

Ordinary `lean -j1 -DwarningAsError=true` import of restored F041 for a fresh named axiom/declaration DAG audit failed (task 435e8ad68f954fd6913dd4d6288e75b7): missing native implementation of Lean.registerTagAttributeExtra (Batteries). Kernel replay is independently successful. AttributeExtra .olean, .ilean, .ir, .olean.private and .olean.server bytes match local C package copies; archived .ir.sig is absent for this module. This identifies a runtime/facet issue, not a proved cause or mathematical rejection. Read-only importModules (loadExts := false) full graph scan task d00bde0cdf054501a320fd707e66ca8c timed out at 100 s without new audit output; official-package full hash comparison/probe 2ed470f0a1414b0c91d419f9a317985b timed out at 90 s before any complete result. No original mathematical source or cached object modified. No new DAG or axiom audit success claimed. Prior exact F041 named audit remains historical. Next necessary action is targeted interpreter/native facet diagnosis and exact compatible consumer imports, not repeated large scans or wholesale recompilation. Use fixed source versions and the original input boundary.

F041 still relative to explicit ClassicalInputs (actual same-spectrum applicability); singleton/joint retain that premise and their original mask/parameter restrictions. Complete signed PP including the non-Brun Full87 complement, actual retained moving family and hUpper remain OPEN. F044 historical fixed source closure unaffected; three separately recovered F044 objects still lack complete historical P1 import closure. S1 terminal closures 0, frozen formula closures 0, new numerical coverage 0. Reuse reference attachment unavailable, frozen scope and actual roots used.
