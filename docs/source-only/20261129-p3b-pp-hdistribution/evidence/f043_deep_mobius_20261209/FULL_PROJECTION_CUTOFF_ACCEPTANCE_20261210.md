# F043 — exact zero-conductor difference and physical max cutoff
Baseline 73b96a74b4a5b6f4d0f11b0a0ffb39f472a06421; source commit be7bceadcd9ab9c41f00ca69ee5541a5877339d4. S1 b=3/4, frozen F041/F043/S2 unchanged. Source-only project module ImbalancedChen.P3BActualFullProjectionCutoff. No new mathematical input. Same actual Row, owner, physical eligibility, original signed small coefficient, unit-slot mask and cell complement.

## Necessary suppliers
- highDiscrepancy_zero_sub_eq_low: H_0(q)-H_R(q)=L_R(q) for positive q, direct reuse of highDiscrepancy_sub_eq_band at 0 and positive conductor.
- Private highDiscrepancy_eq_zero_of_level_le: if 0<q<=R, high projection vanishes by conductor_dvd_level.
- modeHighRemainderAbove_eq_max_cutoff: exact equality of original high remainder with physical cutoff D and max(D,R); q=0 causes no problem because the physical cut is false. Uses the private supplier at actual product a*q, does not change the original sums.

## Actual validation
Slava's Compile Env, pinned Lean 4.33.0-rc1, isolated /workspace/b-f043-full-cutoff-20261210-5Sik7i. No large rebuild. Previous full-projection source/object hashes matched prior receipt.
Compile command: lean -o ImbalancedChen/P3BActualFullProjectionCutoff.olean ImbalancedChen/P3BActualFullProjectionCutoff.lean with LEAN_PATH=/workspace/b-f043-low-projection-20261209-r1/lib plus its parent-lean-path.txt.
First build 668634f122724874afd1cabaaba2da8c exit 1: missing namespace AnalyticNumberTheory.LargeSieve for nonprincipalCharacters; corrected without changing statement.
Build 540084a911d54767b7f167db9a7adc74 exit 0, elapsed 44.38s, peak RSS 7751460 KiB. #print axioms both public declarations: [propext, Classical.choice, Quot.sound].
First checker 4cbbea0262dc4343bfaddfe6f37b7a8f exit 1 due to same-prefix cached dependency lookup in isolated directory. Added symlinks to existing cached .olean files in LEAN_PATH order, no modification to accepted caches, no rebuilt dependencies.
Final independent leanchecker ImbalancedChen.P3BActualFullProjectionCutoff task 8f6f2f83b8f2457190a3da3744c71a10 exit 0, elapsed 29.14s, RSS 7093192 KiB.
Source SHA256 bbec0b44548e1cdef789eefa83f0e3b8fcc5cb63f5800dc5580661e4a6665930; object SHA256 e36fb129507aa8b364ae0fa0952aa9c913bae9c4ee7de6770a9e3c182a81d27f. GitHub readback exactly matches checked source, blob 93754ae3727919e89c7f293c3a7648ab715c3680. Actual object retained in isolated scratch; no new release archive or clean restore, no root build.
 
## Terminal delta
Before: complete beta projection accepted; finite high-low identity and physical cutoff comparison missing; signed full tail missing.
After: 2 public necessary suppliers, 1 private supporting lemma, compiled + independent kernel verification. No new frozen F closure (0), no unique numerical coverage (0), F041/F043 OPEN. No new external inputs. Matching density and original same-family F041 spectrum still unresolved.
Next: use existing private modeHighRemainderAbove_sub_conductor_le_pool at R=0, S=log-half cutoff, common physical cutoff max(D,S), Q=floor(N^(3/5)); rewrite the positive q terms by highDiscrepancy_zero_sub_eq_low. Consume eventually_owner_full_lowProjection_logAccuracy, ownerBank_card and modeScalar_norm_le_log_sq with existing low_mode_budget_cancel. Obtain exact difference bound 468*C*N/log^P N, then integrate into existing checked_original_upper_from_logHalf_tail with original quantifier order and exclusions. This does not prove the remaining signed high physical tail. No optional new spectral or general rectangle framework.
