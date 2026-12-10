# F043 — accepted zero gcd logarithmic budget

Baseline bf776a2dcfc378c814beb72aa685ff208ae2e55c. S1 hUpper b=3/4; frozen S2/F041/F043 unchanged. Exact unchanged log source bc17f5cd1d1f2458e6f93a2fe267962d735fd7b2 blob 6e5545c78d7f51152d858215cf251b4f78cecca2. Enlarged bounded import budget succeeded, no rebuild or source modification. Accepted reciprocal_actual_zero_gcd_sum_log_le using existing Mathlib harmonic_le_one_add_log and already accepted finite arithmetic. Task a8be5f133ec949cca7619dbab2910676: {"task_id":"a8be5f133ec949cca7619dbab2910676","state":"succeeded","cwd":"/workspace","timeout_seconds":435,"cpus":2,"memory_mib":6000,"created":1796883200.5471447,"started":1796883243.9386804,"ended":1796883335.5984626,"exit_code":0,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-zero-gcd-log-r2-20261210.mTST9i
/workspace/b-f043-gcd-harmonic-finite-r3-20261210.j2OsZG/ReciprocalGcdHarmonicFinite.olean: OK
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/b-f043-gcd-harmonic-finite-r3-20261210.j2OsZG/ReciprocalGcdHarmonicFinite.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/Harmonic/Bounds.olean
PHASE_HARMONIC_FACETS
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/Harmonic/Bounds.ir 2048
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/Harmonic/Bounds.ir.sig 176
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/Harmonic/Bounds.olean 14728
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/Harmonic/Bounds.olean.private 178608
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/Harmonic/Bounds.olean.server 2128
PHASE_IMPORT_ONLY_LONG
harmonic_eq_sum_Icc {n : ℕ} : harmonic n = ∑ i ∈ Finset.Icc 1 n, (↑i)⁻¹
harmonic_le_one_add_log (n : ℕ) : ↑(harmonic n) ≤ 1 + Real.log ↑n
	Command being timed: "timeout 180s lean -DElab.async=false -DwarningAsError=true ImportOnly.lean"
	User time (seconds): 57.86
	System time (seconds): 5.18
	Percent of CPU this job got: 98%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 1:04.12
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3063272
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 1782
	Minor (reclaiming a frame) page faults: 75748
	Voluntary context switches: 1917
	Involuntary context switches: 324
	Swaps: 0
	File system inputs: 308040
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
IMPORT_ONLY_PASS
PHASE_STRICT
'ImbalancedChen.Part3.reciprocal_actual_zero_gcd_sum_log_le' depends on axioms: [propext, Classical.choice, Quot.sound]
	Command being timed: "timeout 60s lean -DElab.async=false -DwarningAsError=true -o ReciprocalZeroGcdLogBudget.olean -i ReciprocalZeroGcdLogBudget.ilean ReciprocalZeroGcdLogBudget.lean"
	User time (seconds): 5.75
	System time (seconds): 1.32
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:07.10
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3086804
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 83
	Minor (reclaiming a frame) page faults: 74982
	Voluntary context switches: 258
	Involuntary context switches: 31
	Swaps: 0
	File system inputs: 720
	File system outputs: 120
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
95400e70f2a5afed4aebc9f94ad0285636e16e353d054cab83c50c5dfc70037b  ReciprocalZeroGcdLogBudget.lean
3fb7ae558577a807b68e1306e62ea9aea83cd9279d341c7e643280d27c8ba319  ReciprocalZeroGcdLogBudget.olean
f4f919415add4cc13002f392f45ee06e45f42a5ac860c02259c27df12fddc68d  ReciprocalZeroGcdLogBudget.ilean
STRICT_PASS
PHASE_KERNEL
	Command being timed: "timeout 120s leanchecker ReciprocalZeroGcdLogBudget"
	User time (seconds): 3.73
	System time (seconds): 14.63
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:18.52
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 2730012
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 0
	Minor (reclaiming a frame) page faults: 61046
	Voluntary context switches: 1355
	Involuntary context switches: 105
	Swaps: 0
	File system inputs: 10720
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
ImbalancedChen.Part3.reciprocal_actual_zero_gcd_sum_log_le (d A U : ℕ) (hd : 0 < d) (hA : 0 < A) :
  (∑ n ∈ Finset.Icc 1 U,
      ∑ n' ∈ Finset.Icc 1 U,
        have g := n.gcd n';
        have a := n / g;
        have b := n' / g;
        have L := (d * n).lcm (d * n');
        ↑(L.gcd (A * (max a b - min a b))) / ↑L) ≤
    ↑U * (↑A.divisors.card * (1 + Real.log ↑U)) ^ 2
'ImbalancedChen.Part3.reciprocal_actual_zero_gcd_sum_log_le' depends on axioms: [propext, Classical.choice, Quot.sound]
KERNEL_IMPORT_PASS

```
Import 64.12s (user57.86s, sys5.18s), strict7.10s, independent kernel18.52s, reimport and foundational axiom audit passed. Archive task c99d1ec1f4a84862bb789b0798ad505e exit0; ZIP19527 bytes SHA256 af7a9ea371ba656827903bfa09a709f155b867b025305794ba711f7ce0878199; repository Base64 fallback 84fd187ebd48096a73891307bc15aa835f1e9d84 blob 350a0d2f6b13c5de813650eb6c55cd4ef70ac832, exact 26037-char readback. No Release asset, no independent fresh restore. Preserve /workspace/b-f043-zero-gcd-log-r2-20261210.mTST9i and accepted dependencies. Actual log bound U*(tau(A)*(1+log U))^2 now checked; actual signed substitution has separately accepted finite harmonic version, joint signed-log instantiation and divisor-subpower application still need consumer binding. Do not count this as whole second moment.

Next exact existing ReciprocalPairPhase.lean source 9dde9d410c72bba04967cc1a99536fa4ff8137f1 blob 8652b41def9f376796dde4990f5639637995e5d7, previously stopped on import-only55s. One changed-budget recovery based on actual successful log import64.12s; verify prior accepted ZMod object SHA and exact source, resolve dependencies, import180s, strict60s, kernel120s, reimport60s, total435s, 2cpu6000MiB. No new source or theorem candidates. Task b55b8add5c264968b3a80534b1eef3c8: {"task_id":"b55b8add5c264968b3a80534b1eef3c8","state":"failed","cwd":"/workspace","timeout_seconds":435,"cpus":2,"memory_mib":6000,"created":1796883493.9803338,"started":1796883493.9872916,"ended":1796883510.7462442,"exit_code":1,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-reciprocal-phase-r2-20261210.b8V1l6
/workspace/b-f043-reciprocity-zmod-r2-20261210.J1pOuq/ReciprocalZModBinding.olean: OK
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Complex/CircleAddChar.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Tactic/FieldSimp.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Ring.olean
/workspace/b-f043-reciprocity-zmod-r2-20261210.J1pOuq/ReciprocalZModBinding.olean
PHASE_IMPORT_ONLY_LONG
ZMod.stdAddChar_coe {N : ℕ} [NeZero N] (j : ℤ) : ZMod.stdAddChar ↑j = Complex.exp (2 * ↑Real.pi * Complex.I * ↑j / ↑N)
Complex.exp_add (x y : ℂ) : Complex.exp (x + y) = Complex.exp x * Complex.exp y
	Command being timed: "timeout 180s lean -DElab.async=false -DwarningAsError=true ImportOnly.lean"
	User time (seconds): 10.36
	System time (seconds): 2.73
	Percent of CPU this job got: 93%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:13.96
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3468796
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 1288
	Minor (reclaiming a frame) page faults: 83184
	Voluntary context switches: 2275
	Involuntary context switches: 57
	Swaps: 0
	File system inputs: 465784
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
IMPORT_ONLY_PASS
PHASE_STRICT
ReciprocalPairPhase.lean:17:23: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  HMul ℤ (ZMod L) ?m.62

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
ReciprocalPairPhase.lean:40:23: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  HMul ℤ (ZMod L) ?m.287

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
'ImbalancedChen.Part3.reciprocal_pair_common_denominator_phase' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
Command exited with non-zero status 1
	Command being timed: "timeout 60s lean -DElab.async=false -DwarningAsError=true -o ReciprocalPairPhase.olean -i ReciprocalPairPhase.ilean ReciprocalPairPhase.lean"
	User time (seconds): 1.95
	System time (seconds): 0.75
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:02.71
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3485300
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 3
	Minor (reclaiming a frame) page faults: 82528
	Voluntary context switches: 244
	Involuntary context switches: 23
	Swaps: 0
	File system inputs: 720
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1

```
If import again fails, stop same-condition retry; if actual proof error, repair only diagnostic. Root still needs literal phase and pair binding, sharp reciprocal prefix, Abel variation, second moment and original owner consumer. New independent accepted declarations +1; archive +1; certified finite coverage 0; S1/frozen formula closures 0. No new external inputs, no A/C/G19 edits. Main skill read.