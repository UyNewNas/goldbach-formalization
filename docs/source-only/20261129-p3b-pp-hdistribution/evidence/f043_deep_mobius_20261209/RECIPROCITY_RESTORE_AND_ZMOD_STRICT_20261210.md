# F043 — clean archive restoration and strict ZMod build

Baseline 315712cd3645b7df93015333cd0eca129fd94d77; S1 hUpper b=3/4; frozen S2/F041/F043 unchanged. Accepted integer core remains f29029015fbaa2bfdb8a58151eec2bed62d436fe, repository ZIP Base64 10d77baf19089de1b7fd4b43f0f5836252d7e10b. Clean extracted integer object verified SHA256, independent leanchecker, import and axiom check; RESTORE_PASS. This is durability/restore evidence, not a new mathematical theorem.

ZMod exact revised source commit 3277fcf52b9c7a551ad04c274c546e23371ea455 blob bc6b3d2eab7c23f5fb3b15da24db6c7e25ce473e. Strict compilation succeeded after import-only prewarm, with only propext, Classical.choice, Quot.sound. Actual task fd5e0052c59245c58aa774e044b2bf8a: {"task_id":"fd5e0052c59245c58aa774e044b2bf8a","state":"succeeded","cwd":"/workspace","timeout_seconds":125,"cpus":2,"memory_mib":5000,"created":1796879807.1197069,"started":1796879976.242203,"ended":1796879998.6890097,"exit_code":0,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-reciprocity-zmod-r2-20261210.J1pOuq
core.zip: OK
ReciprocalCommonDenominator.lean: OK
ReciprocalCommonDenominator.olean: OK
ReciprocalCommonDenominator.ilean: OK
ImportCheck.lean: OK
ImbalancedChen.Part3.reciprocal_pair_common_denominator_int (q L t j B B' x y A : Int) (ht : q * t = 1 + L * j)
  (hx : B * x = L) (hy : B' * y = L) :
  B * -(x * j) = 1 - q * t ∧
    B' * -(y * j) = 1 - q * t ∧
      A * (-(x * j) - -(y * j)) = -(A * (x - y) * j) ∧ L * -(A * (x - y) * j) = A * (x - y) - q * (A * (x - y) * t)
'ImbalancedChen.Part3.reciprocal_pair_common_denominator_int' depends on axioms: [propext, Quot.sound]
RESTORE_PASS
PHASE_IMPORT_ONLY
ZMod.coe_mul_inv_eq_one {n : ℕ} (x : ℕ) (h : x.Coprime n) : ↑x * (↑x)⁻¹ = 1
	Command being timed: "timeout 55s lean -DElab.async=false -DwarningAsError=true ImportOnly.lean"
	User time (seconds): 18.00
	System time (seconds): 1.93
	Percent of CPU this job got: 98%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:20.17
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1829592
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 341
	Minor (reclaiming a frame) page faults: 45366
	Voluntary context switches: 363
	Involuntary context switches: 107
	Swaps: 0
	File system inputs: 99872
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
IMPORT_ONLY_PASS
PHASE_STRICT
'ImbalancedChen.Part3.reciprocal_pair_common_denominator_zmod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
	Command being timed: "timeout 45s lean -DElab.async=false -DwarningAsError=true -o ReciprocalZModBinding.olean -i ReciprocalZModBinding.ilean ReciprocalZModBinding.lean"
	User time (seconds): 1.28
	System time (seconds): 0.46
	Percent of CPU this job got: 98%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.78
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1849508
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 30
	Minor (reclaiming a frame) page faults: 44787
	Voluntary context switches: 143
	Involuntary context switches: 10
	Swaps: 0
	File system inputs: 1232
	File system outputs: 184
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
17c9e2717b9252f1071fc7dabc9cf470ba57db24c5ec20c1ecd5437455c4a3e7  ReciprocalZModBinding.lean
3b1e30ca43f99a86383bf8943a8aaf09fcd79378977e41b7f767fbab6d5f02ec  ReciprocalZModBinding.olean
dd508754fa4d1826f5f77edbb3165dfa937e90c7c1dda242609a82f8ad68bd41  ReciprocalZModBinding.ilean
STRICT_PASS

```
Import only 20.17s, strict 1.78s, exit0. This validates the combined staged import and exact pinned inverse cancellation optimization, not a controlled comparison attributing all time saving to a single change. Newly compiled local necessary declaration ImbalancedChen.Part3.reciprocal_pair_common_denominator_zmod; independent ZMod kernel check still pending. Task 3a2399dcd01a4b9381b7b13d2e239074 state {"task_id":"3a2399dcd01a4b9381b7b13d2e239074","state":"queued","cwd":"/workspace","timeout_seconds":85,"cpus":2,"memory_mib":5000,"created":1796880039.9155693,"started":null,"ended":null,"exit_code":null,"cancel":0,"truncated":0} checks exact source and objects, leanchecker, import, axiom list and then produces an archive for readback. It must succeed before counting full acceptance. Its archive is incremental and requires the separately accepted/restored Init core and original pinned Mathlib closure.

No further source wrapper or heavy build submitted. Next obtain independent checker and archive receipt, then actual exponential phase identity with original reciprocalPhase and stdAddChar, followed by prefix/variation/gcd sum and real second moment. No new external inputs, certified finite coverage 0, new S1/frozen formula closures 0. F041/F043 OPEN. No A/C/G19 edits. Main skill reread.