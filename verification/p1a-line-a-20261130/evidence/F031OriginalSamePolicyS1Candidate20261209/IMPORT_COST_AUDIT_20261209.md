# S1 joint-schedule import-cost gate — round 10 (2026-12-09)

Scope: Mainline A only, F031 → F032/F037, S1 b=3/4. Base 0511a829ee33a13046038488de2b36caacd586da. Preserve the original 1106 formulas and both independent reserves. Do not change production imports or G19.

## Executed validation

Worker: Slava Compile Env, Lean 4.33.0-rc1 (62eed1db4d67327ec8120be05f1a1b0847d74561).
Isolated scratch: /workspace/f031-s1-schedule-audit-20261209.Yp3BYG.
Candidate Git blob 99abbe3f38f07fa3816a707252e757fc7fcf9ba5; tested SHA256 b44bc64053c7419e85c4b000bbfa77a12d34ade8fc56278d2a93c755cb47947f.

- Task fadcfc623abc4e41bcf5d85c41db9bda: timeout 12s lean P4AActualJointDensityScheduleS1Certificate.lean with the previous accepted LEAN_PATH. Actual Lean exit 1: missing ImbalancedChen/P4AActualRefinableArchivePayment.olean. No theorem elaboration or kernel replay.
- Static source-import traversal from the exact four candidate imports (stop at objects found on prior LEAN_PATH): 900 unique project modules encountered, 797 missing objects, 103 found objects, 0 missing canonical source. Individual missing closures: archive payment 408; catalogue schedule 619; certificate endpoint 0; fifth floor integral 525 (overlapping, not additive). This is a static path-specific scan, not a declaration DAG or a lower bound on necessary work.
- Task cbe9c3fc3ca64014babe58a564d47d14: all 154 project objects in the previous acceptance receipt matched SHA256. In 233 bounded cache directories, 173 of the 797 missing module names have candidate objects, 624 have none found. None of the three missing direct imports was found. Candidate objects are not accepted merely because a filename exists; no cache was copied from other lines. Scan skipped top-level g19 directories for candidate discovery; no production jobs modified.
- Task fffd4ae110dc4fda80e10175b8b9ad1a: existing P2OriginalCertificateBudgetAssembly, P2StageOneUpperBudget and P2StageOneRetainedAscendingBudget objects each matched their recorded SHA256 and each prior strict/kernel exit 0. Combined import probe (F031 conditional endpoint + existing retained ascending budget), strict warnings, 25s timeout: actual Lean exit 124, no diagnostics. Compatibility unverified; the prior separate receipts remain valid.

## Cost decision and exact next cut

Stop default full old-schedule restoration; preserve source candidate without production import. Compare existing retained receiver P2StageOneRetainedAscendingBudget.upperCap_of_same_rho_retained_ascending_credit (canonical blob 5314c17897c92c7d1ccf91fca0ff47951db0db2b), K1=3380883/500000, selected G16 floor 790845968550146268433692/2^96. This is an already compiled scalar receiver, not proof of physical gain. Its required premises remain actual parent-six bound, nonnegative radial, actual ascending lower bound, finite and coefficient errors, actual same-rho density inequality.

Existing overlay P4AStageOneRetainedEighthDensity (blob d917c817e5f8c3b9e6f1788d6db52b65c1fd2ca2) uses ordinary sourceData, not expanded G3 union; do not subtract G3 on an unmatched policy. P1Full87ActualIntegralGain.exists_ordinary_source_gain and P1Full87ActualCompilerPayment.actual_rate (latter blob f5082f06f47be84b3a79dcc1dbbedee2131a89a6) are generic in actual OriginalData; inspect verified receipts and minimal source-identity-preserving reuse for the same union before writing new lemmas. Preserve independent error allowances, do not pay compiler reserve twice. Do not treat a historical source-only declaration or an unverified cache as accepted.

Terminal delta: F031 explicit hSource/hGeometry/hNumeric/hSum unchanged; actual same-policy parent-six, retained ascending integral, same-rho connection and reserve accounting remain open. New frozen formula closures 0; S1 root closures 0; new certified finite coverage 0. Existing conditional endpoint and existing scalar receipts preserved. No new proof body, axioms, or numerical premises. No new objects accepted. Next indispensable action: verify compatible import/identity of retained receiver and actual policy supplier, then instantiate the same-policy parent-six path without rebuilding optional old schedule. The previous 25s timeout is not a mathematical failure. No claims of kernel replay in this round.

Supporting plugin reference files were inaccessible in the previous round; the established S1/reuse-first rules and main skills remain the basis for this bounded audit.
