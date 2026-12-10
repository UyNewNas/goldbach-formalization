# F043 — accepted finite gcd harmonic and actual zero-frequency consumer

Baseline 5a48b889b4621768a8ad0f279b2bafffd92de64e. S1 hUpper b=3/4, frozen S2/F041/F043 unchanged. Second attempt 1230f6e095bf446bafa6a32656247df4 failed because conv_lhs rewrote both occurrences of d, leaving d/(d*1). Explicit calc chain inserts d*1 only in numerator and applies div_mul_div_comm and div_self. No new hypothesis or dependency. Final source 6b82013e2a28aa2ec13d6adef05fd9367856e8c0 blob ded496564214983a9be4af6365c60af0a02cf593. Both reciprocal_pair_gcd_harmonic_finite_le and reciprocal_actual_zero_gcd_sum_harmonic_le independently accepted. Actual task c37caab5e2fc4dbcbcea14833d8373b1: {"task_id":"c37caab5e2fc4dbcbcea14833d8373b1","state":"succeeded","cwd":"/workspace","timeout_seconds":110,"cpus":2,"memory_mib":5000,"created":1796882572.0496802,"started":1796882572.0563824,"ended":1796882589.8358974,"exit_code":0,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-gcd-harmonic-finite-r3-20261210.j2OsZG
/workspace/b-f043-actual-zero-sum-r2-20261210.WPoBje/ReciprocalActualZeroGcdSum.olean: OK
PHASE_STRICT
'ImbalancedChen.Part3.reciprocal_pair_gcd_harmonic_finite_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.Part3.reciprocal_actual_zero_gcd_sum_harmonic_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
	Command being timed: "timeout 35s lean -DElab.async=false -DwarningAsError=true -o ReciprocalGcdHarmonicFinite.olean -i ReciprocalGcdHarmonicFinite.ilean ReciprocalGcdHarmonicFinite.lean"
	User time (seconds): 0.97
	System time (seconds): 0.31
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.29
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1753776
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 3
	Minor (reclaiming a frame) page faults: 42827
	Voluntary context switches: 219
	Involuntary context switches: 26
	Swaps: 0
	File system inputs: 40
	File system outputs: 264
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
dff289817a733481752bb01dc99c04665e44920ba801d5f01543142d53e3d01e  ReciprocalGcdHarmonicFinite.lean
2a5228a7266900b21ac438b72c26b54db90c0ab48bb05b482e85eb1b817c03f3  ReciprocalGcdHarmonicFinite.olean
342782dc117775442a739196acf2e9cb8573f3847be77f493848c77c7487c9c9  ReciprocalGcdHarmonicFinite.ilean
STRICT_PASS
PHASE_KERNEL
	Command being timed: "timeout 40s leanchecker ReciprocalGcdHarmonicFinite"
	User time (seconds): 2.98
	System time (seconds): 12.32
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:15.45
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1501308
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 0
	Minor (reclaiming a frame) page faults: 36309
	Voluntary context switches: 1422
	Involuntary context switches: 73
	Swaps: 0
	File system inputs: 11552
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
ImbalancedChen.Part3.reciprocal_actual_zero_gcd_sum_harmonic_le (d A U : ℕ) (hd : 0 < d) (hA : 0 < A) :
  (∑ n ∈ Finset.Icc 1 U,
      ∑ n' ∈ Finset.Icc 1 U,
        have g := n.gcd n';
        have a := n / g;
        have b := n' / g;
        have L := (d * n).lcm (d * n');
        ↑(L.gcd (A * (max a b - min a b))) / ↑L) ≤
    ↑U * (↑A.divisors.card * ∑ a ∈ Finset.Icc 1 U, 1 / ↑a) ^ 2
'ImbalancedChen.Part3.reciprocal_pair_gcd_harmonic_finite_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.Part3.reciprocal_actual_zero_gcd_sum_harmonic_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
KERNEL_IMPORT_PASS
ZIP_BYTES 43162 SHA256 63f6d66a71e49a214622db99b7f8219f57d16653efa8682cba4f635b82b8bcc3

```
Strict 1.29s, kernel15.45s, actual import and both axiom checks PASS, only propext/Classical.choice/Quot.sound. No generated sorryAx accepted. ZIP 43162 bytes SHA256 63f6d66a71e49a214622db99b7f8219f57d16653efa8682cba4f635b82b8bcc3; actual repository Base64 archive 7cd299c031c235b95b02a2237cbae8a0c1cecfdc blob 332e8acd7d9e00dc4e0353c661af5d994f83b201, exact 57553-character readback. Not Release; no independent fresh restore. Preserve /workspace/b-f043-gcd-harmonic-finite-r3-20261210.j2OsZG and accepted dependencies. Finite actual zero gcd bound U*(tau(A)*H_U)^2 is now accepted, no U<A premise required. Nonnegative majorant only; signed |C|=|Nk|abs(b-a) still needs actual phase consumer binding.

New direct log consumer reciprocal_actual_zero_gcd_sum_log_le, source bc17f5cd1d1f2458e6f93a2fe267962d735fd7b2 blob 6e5545c78d7f51152d858215cf251b4f78cecca2. Reuses checked finite sum and original real_reciprocal_sum_eq_harmonic proof via harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div; pinned Mathlib.NumberTheory.Harmonic.Bounds harmonic_le_one_add_log U, same pinned source previously audited blob 9bf769b83daeb500e353628263c71d5253632220. No fresh harmonic theory or log bound, no Fourier import. Result U*(tau(A)*(1+log U))^2. Actual task dd6791543cd741df9ede9e9a2fbcf39d {"task_id":"dd6791543cd741df9ede9e9a2fbcf39d","state":"running","cwd":"/workspace","timeout_seconds":170,"cpus":2,"memory_mib":6000,"created":1796882659.8325398,"started":1796882659.8392322,"ended":null,"exit_code":null,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-zero-gcd-log-20261210.eiWFuQ
/workspace/b-f043-gcd-harmonic-finite-r3-20261210.j2OsZG/ReciprocalGcdHarmonicFinite.olean: OK
PHASE_IMPORT_ONLY

```
Import-only55s, strict35s, independent kernel45s, reimport20s, total170s,2cpu6000MiB; exact object/source checks. New log source is NOT accepted yet. Terminal delta: S1 hUpper/F043 actual .12/.32/.56 row | zero completion budget | original ordinary reciprocal prefix / modulus second moment | before finite harmonic pending | reuse accepted actual zero sum and finite image API | after finite harmonic + actual aggregate checked and archived, log application pending | new independent local declarations +2, archive +1, certified finite coverage 0, S1/frozen closures 0 | root OPEN. Next log receipt, then bind actual signed |C|, divisor subpower and original prefix/variation/second moment. Phase import remains blocked; no unchanged heavy retry. No new external assumption, no A/C/G19 edits. Main skill read.