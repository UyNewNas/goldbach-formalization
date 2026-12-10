# F043 — actual full projection / log-half mode difference

Baseline 51f6148c25c67946b77c7b8d7916b642a2e9574f; source commit a441e06d3bd703633c3d0d1fec63492fe78ad7ef. S1 b=3/4; original F041/F043 and S2 unchanged. New public necessary supplier: ImbalancedChen.P3BActualTaggedSmoothRemainder.eventually_modeFullProjectionAbove_sub_logHalf_logAccuracy. This proves only the difference bound, not either signed remainder separately.

## Original inputs and consumption
For R=floor(sqrt(N)/log(N)^(P+2097160)), D=floor(N^(191/384)), Q=floor(N^(3/5)), the actual full mode at conductor 0 and physical cutoff max(D,R) differs from the original log-half mode at R,D by O(N/log^P N). Same actual Row, owner, cell complement, physical support, unit exclusion, signed coefficient, and existing active modulus cap. The owner constant C is multiplied by 36*13=468.
Reuse: eventually_owner_full_lowProjection_logAccuracy, highDiscrepancy_zero_sub_eq_low, modeHighRemainderAbove_eq_max_cutoff, private modeHighRemainderAbove_sub_conductor_le_pool and low_mode_budget_cancel, ownerBank_card, modeScalar_norm_le_log_sq. No new analytic assumption.
Proof quantifiers retain constants before N and rows, same width hypotheses. No numeric table work.

## Actual evidence
Slava's Compile Env, Lean 4.33.0-rc1; isolated /workspace/b-f043-full-mode-20261210-En4JBS. Prior full projection and cutoff source/object SHA256 matched receipts. Initial build task 0015eb8c9a3345a8a0626edbfc57f9a0 exit 1 due to same-prefix dependency lookup; reused isolated symlink layout, including the prior root-named full-low-projection object under canonical import path, no source modification or rebuild of dependencies. A clean standard Lake rebuild is not claimed.
Build task 587d42a9a818419b8cc2412b13423507 exit 0, elapsed 11.99 s, peak RSS 7750200 KiB; #print axioms [propext, Classical.choice, Quot.sound].
Independent leanchecker task 74f3a75c5844425da34026fb81707f4b exit 0, elapsed 22.35 s, peak RSS 7077812 KiB.
Source SHA256 fd324378d1031d7ea40bbe68116d37ec22d809c7173a40f28075ef626b0b22ae; object SHA256 2018e51be0840633ddb7e9219f96578c9e52583d38a96483d131c422e869f934. GitHub readback matches compiled source; blob 2867b0a8e3263181b5d86b90af39462208324959.
Focused build: lean -o ImbalancedChen/P3BActualFullProjectionMode.olean ImbalancedChen/P3BActualFullProjectionMode.lean; independent leanchecker ImbalancedChen.P3BActualFullProjectionMode. LEAN_PATH prepends isolated mode directory, cutoff directory, previous full projection directory, /workspace/b-f043-low-projection-20261209-r1/lib and its parent-lean-path.txt. New object retained locally; Release upload and clean restore not performed.

## Terminal delta and next node
Before: actual mode difference estimate missing, terminal adapter missing, full signed tail missing.
After: mode difference accepted, one necessary public declaration, 0 new frozen F closures, 0 numeric coverage; F041/F043 still OPEN. Next consume the exact mode difference with P=17 in checked_original_upper_from_logHalf_tail, using norm triangle inequality and preserving original width/delta quantifier order, row exclusions and all other inputs; this replaces its tail premise with the same full signed physical remainder bound, not a proof of that premise. Matching density and same-family F041 spectral applicability remain unresolved. No expansion into other lines or optional helper families.
