# F043 — accepted normalized actual zero gcd sum

S1 hUpper b=3/4; frozen S2/F041/F043 unchanged. Source ab65982beaee6a22b2b0a552ed29c8d064d18e12 blob 426dfd035e8fb1580fb01f094ce0c28da6170650. Initial strict task 48ff16bf8c864e168b9c06ea7c4b1763 failed because mul_div_mul_left₀ unavailable; corrected using inverse div_mul_div_comm and div_self without new imports. No failed-source declaration accepted. Both pointwise reciprocal_actual_pair_zero_ratio_le and actual finite reciprocal_actual_zero_gcd_sum_le strictly compiled with original accepted group sum and actual pair gcd suppliers, independent checker and import succeeded. Actual task cfe49dd1cd0b4790b6cd78a4b079f258: {"task_id":"cfe49dd1cd0b4790b6cd78a4b079f258","state":"succeeded","cwd":"/workspace","timeout_seconds":105,"cpus":2,"memory_mib":5000,"created":1796881918.372778,"started":1796881918.379785,"ended":1796881937.3436575,"exit_code":0,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-actual-zero-sum-r2-20261210.WPoBje
/workspace/b-f043-gcd-group-sum-r2-20261210.eXFgQX/ReciprocalPairGcdGroupSum.olean: OK
PHASE_STRICT
'ImbalancedChen.Part3.reciprocal_actual_pair_zero_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.Part3.reciprocal_actual_zero_gcd_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
	Command being timed: "timeout 35s lean -DElab.async=false -DwarningAsError=true -o ReciprocalActualZeroGcdSum.olean -i ReciprocalActualZeroGcdSum.ilean ReciprocalActualZeroGcdSum.lean"
	User time (seconds): 0.83
	System time (seconds): 0.43
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.27
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1730916
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 3
	Minor (reclaiming a frame) page faults: 41569
	Voluntary context switches: 194
	Involuntary context switches: 12
	Swaps: 0
	File system inputs: 136
	File system outputs: 232
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
ff24c470b1ed2f35d5f349195ace9d9337867e2fe750f174f91e2e5cde84e262  ReciprocalActualZeroGcdSum.lean
cbfb398993f0d2428eccad9cc4396be2b2939929673c33a8b5c5bef6f8bae42a  ReciprocalActualZeroGcdSum.olean
2c77c11423ac0fe0dfb95e1a207453369e8e4eb6ca74198f3d3babdcf324a2cd  ReciprocalActualZeroGcdSum.ilean
STRICT_PASS
PHASE_KERNEL
	Command being timed: "timeout 40s leanchecker ReciprocalActualZeroGcdSum"
	User time (seconds): 3.38
	System time (seconds): 13.00
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:16.49
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1482164
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 0
	Minor (reclaiming a frame) page faults: 36016
	Voluntary context switches: 976
	Involuntary context switches: 76
	Swaps: 0
	File system inputs: 7792
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
ImbalancedChen.Part3.reciprocal_actual_zero_gcd_sum_le (d A U : ℕ) (hd : 0 < d) :
  (∑ n ∈ Finset.Icc 1 U,
      ∑ n' ∈ Finset.Icc 1 U,
        have g := n.gcd n';
        have a := n / g;
        have b := n' / g;
        have L := (d * n).lcm (d * n');
        ↑(L.gcd (A * (max a b - min a b))) / ↑L) ≤
    ↑U * (∑ a ∈ Finset.Icc 1 U, ↑(a.gcd A) / ↑a) ^ 2
'ImbalancedChen.Part3.reciprocal_actual_pair_zero_ratio_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ImbalancedChen.Part3.reciprocal_actual_zero_gcd_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
KERNEL_IMPORT_PASS

```
Strict 1.27s, independent kernel16.49s, only propext/Classical.choice/Quot.sound. Exact source and both object hashes verified again by archive task ee852b14665f4bf38504da9a99b41805 exit0. ZIP 37808 bytes SHA256 a00f50faa14c62828d5b37f2d65a12679fbe49976a2ba94cd6a2fb8c49b2c742; repository Base64 fallback 2761ef3a684778edd6690de33bfa812c5f98dc35 blob d677fef43240602c6f5104a9a98919fd4b09018a; exact 50413-char readback. No Release asset, no fresh isolated restore yet. Incremental archive depends on pinned Mathlib, group sum, actual pair and zero gcd archives already persisted. Preserve local /workspace/b-f043-actual-zero-sum-r2-20261210.WPoBje and original paths.
Finite sum of actual gcd(L,A D)/L with D=max(a,b)-min(a,b) bounded by U*(sum gcd(a,A)/a)^2, no new hypotheses beyond positive short multiplier. Signed phase |C|=|Nk|D still to be bound at consumer. Diagonal appears solely in upper majorant. Necessary arithmetic aggregate is accepted; scalar harmonic bound still pending (previous heavy import failed). Next narrow harmonic reindex and pinned harmonic theorem, then exact signed phase, sharp prefix, Abel variation, second moment and actual owner consumer. No new external input, no certified finite coverage, S1/frozen terminal closures 0. New independently accepted necessary declarations +2, archive +1. F041/F043 OPEN; no A/C/G19 edits. Main skill reread.