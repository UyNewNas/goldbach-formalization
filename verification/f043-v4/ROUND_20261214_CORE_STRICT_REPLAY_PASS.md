# F043 V4 — core strict replay result (2026-12-14)

Status: three source modules passed isolated strict replay. This is not complete F043 node acceptance, not a clean rebuild of the full historical dependency closure, and not a separate kernel replay.

## Task

- Compile task: `2fafc3c07ce940ea8706d13f2e4e7ddd`
- `task_tag=F043`
- Lean: 4.33.0-rc1
- Strict option: `-DwarningAsError=true`
- Result: task succeeded, exit code 0; all three module invocations exited 0.
- CPU/memory: 2 CPUs / 6144 MiB; parallel-safe isolated `/job` workspace.

## Exact candidate dependency root

`/workspace/f030-b13-moving-fiber-accept-20261212.lKOPuT/lib`

| Imported object | SHA-256 |
|---|---|
| `AnalyticNumberTheory.olean` | `04b8bfafc39ee85fae091442c68aaf352b12e4c3496f564197d2a170cdc5ca62` |
| `ImbalancedChen/ActualPrimeFineWordMultiplicity.olean` | `32aec382720a6e8e5e90bd0b1285bd7d8e69f294e32097256e8ff2e437f46e88` |
| `ImbalancedChen/LogPrimeBoxMesh.olean` | `9e73c5540abaf6fe58d548dd9cbef08ad8d4d1bc4a943bde85a45cbfe8f1153e` |
| `MathlibNt/SieveTheory/Liu/Weights/LiuWeight.olean` | `541b7774c59b5c33ebfd1bccff6062b2a7c29cb05eb22b14d52a5c7c925f9fb8` |

The pinned source for `ImbalancedChen/LogPrimeBoxMesh.lean` on branch `work/f043-v4-roles-20261213` is Git blob `aa71d706a9f559e18fedfa77566012a310edc0db`. The object above was consumed by this replay; a source-to-object provenance comparison with the historic F043 build remains part of full dependency acceptance.

## Module results

| Module | Source SHA-256 | Output object SHA-256 | Result |
|---|---|---|---|
| `F043V4Roles` | `4a7fa3d6268ff05a06823ff455e279d47bc14c13f649b2de793150d117d1994e` | `e7491f0fdc942ed93204ada3d4530e5e1ce643ed8a05aa32caadd8b4cf0b6996` | PASS |
| `F043V4WholeMeshOrder` | `7512c3bccff428c905d10fcc4e060d2b52dcff34f3bdf67bc0ebde6649780f1` | `6f244d4b6da442a408fa9fb08fa8fb491c36338b2f1bfa3f5c4e355ca5af7d7d` | PASS |
| `F043V4WholeOrderCore` | `821ed87534e2f75521b80939e17b24a28957c03f10ef2d3cd991dfb084f31888` | `9febe37a4f596a5ef6e548684dbb3c9ca44127ec84097b5fd82c00923fe206ea` | PASS |

All `#print axioms` reports for the declarations in these modules contain only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` (or subsets). No `sorryAx`, custom axiom, `admit`, `unsafe`, or `native_decide` was introduced.

## Remaining boundary

- The source-level physical-role characterization and WholeCell-to-computed-tensor candidate still require their own replay and source binding.
- The live medium atom and signed tensor candidates still require their own replay.
- The exact arithmetic remainder / wall term is retained and not yet bounded.
- No global source coverage, PP estimate, or full F043 acceptance is claimed.
- No G19/shared cache files were modified.
