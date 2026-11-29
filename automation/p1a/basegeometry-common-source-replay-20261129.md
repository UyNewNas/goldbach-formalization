# P1.4 full original typed base geometry + P1.5 common source receiver (2026-11-29)

Verified with Lean 4.33.0-rc1 in P1 Private Compiler, using pinned cached Mathlib and existing compiled 143 block owners. The actual source rows are the original 292633x10 signed64 typed blocks (not a surrogate).

- `P1HistoricalFifthBaseGeometryClosure` reuses the ORIGINAL `rows_lower_key_bounds` proof body and all 143 existing `block000..block142_lower_key_bounds` compiled declarations; it does not re-evaluate the blocks.
- Proves all original typed source rows satisfy `baseGeometry`, every `ArchiveIndex` is licensed on this **coarse** base geometry, `licensedIndices = univ`, `residualIndices = empty`, and global owners are drawn from the full original indexed bank.
- Checked source SHA256: `45ebbff580d408df1e916687e6bb23767cf74e692484c9077f71266c0198de45`; compiled .olean SHA256: `f02fd6e0ce646440365f439b74a1684d52d6d6dc03baae881845f696a24f2d91`.
- `P1HistoricalFifthCommonSourceData` constructs the **existing** `P5OriginalCommonRefinedConstructor.OriginalData` with unmodified `rows4/licensed4` parameters, real `J5` and real `rows5`, and provides a full original index bank statement plus exact per-row source witness for P1.5.
- Checked source SHA256: `12835befe125c5c2332ca4f435a67943656a4d99e495994d410aef1bc6be7b95`; compiled .olean SHA256: `f5a7c303786ab8948b90883af822ad4f09cb78caffb456894f10f40a35b5c5d3`.
- Both were compiled and their `.olean` files separately replayed by `leanchecker`; actual imported types and transitive axioms were verified. Axioms subset `[propext, Classical.choice, Quot.sound]`.
- **No new axioms, sorry, admit, native_decide or unsafe.** This is an isolated scope receipt; joint PR GitHub CI/production integration are separate gates.

Critical boundary: `residualIndices=empty` concerns ONLY source geometry (grid=400, mask nonnegative, key lower/upper bounds). Dynamic `gateCheck`, actual Q3/Q4 parent/action, Full87 choices, signed gains, original fourth rows certification, historical middle and independent error budgets remain OPEN. The source-only `P1HistoricalFifthCommonPolicyInputs` module is not compiled, so the new constructor is a checked receiver, not a proved equality to its uncompiled name. Do not promote P1.4/P1.5 board status.
