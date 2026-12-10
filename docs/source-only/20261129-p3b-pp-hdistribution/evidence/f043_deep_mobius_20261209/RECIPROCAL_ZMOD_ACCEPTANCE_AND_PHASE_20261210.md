# F043 — accepted ZMod binding and actual additive-character phase
S1 hUpper b=3/4, frozen S2/F041/F043 unchanged. Local necessary ancestor only, not actual root closure. ZMod source 3277fcf52b9c7a551ad04c274c546e23371ea455 blob bc6b3d2eab7c23f5fb3b15da24db6c7e25ce473e strict task fd5e0052c59245c58aa774e044b2bf8a exit0 1.78s after import-only 20.17s. Independent task 3a2399dcd01a4b9381b7b13d2e239074: {"task_id":"3a2399dcd01a4b9381b7b13d2e239074","state":"succeeded","cwd":"/workspace","timeout_seconds":85,"cpus":2,"memory_mib":5000,"created":1796880039.9155693,"started":1796880237.1897316,"ended":1796880267.336176,"exit_code":0,"cancel":0,"truncated":0}.
```
ReciprocalZModBinding.lean: OK
ReciprocalZModBinding.olean: OK
ReciprocalZModBinding.ilean: OK
PHASE_KERNEL
	Command being timed: "timeout 45s leanchecker ReciprocalZModBinding"
	User time (seconds): 4.47
	System time (seconds): 20.53
	Percent of CPU this job got: 85%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:29.08
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1598880
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 19
	Minor (reclaiming a frame) page faults: 38583
	Voluntary context switches: 42050
	Involuntary context switches: 108
	Swaps: 0
	File system inputs: 346800
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
ImbalancedChen.Part3.reciprocal_pair_common_denominator_zmod (q L B B' : ℕ) [NeZero q] [NeZero L] (t j x y A : ℤ)
  (hqL : q.Coprime L) (hB : B.Coprime q) (hB' : B'.Coprime q) (ht : ↑q * t = 1 + ↑L * j) (hx : ↑B * x = ↑L)
  (hy : ↑B' * y = ↑L) : ↑A * ((↑B)⁻¹ - (↑B')⁻¹) = ↑(-(A * (x - y) * j)) ∧ ↑t = (↑q)⁻¹
'ImbalancedChen.Part3.reciprocal_pair_common_denominator_zmod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
KERNEL_IMPORT_PASS
ZIP_BYTES 30044 SHA256 399cc3b43ecfa642933551c6bdcf62d3d6531991a85661d89647131a1fbd1696

```
Exact source hash and both objects checked. Independent kernel exit0 29.08s, import and axioms pass, foundational propext/Classical.choice/Quot.sound. Actual declaration ImbalancedChen.Part3.reciprocal_pair_common_denominator_zmod. Incremental ZIP archive 30044 bytes SHA256 399cc3b43ecfa642933551c6bdcf62d3d6531991a85661d89647131a1fbd1696; repository ReciprocalZModBinding.zip.b64 at d3d22f36bc34c8b8b25f440a367481e33c171f8c, blob ce144a0c69a54b844e65881548a86e6d2510261e, exact 40061-char readback. No Release asset; clean restore of this new incremental ZIP not yet executed, original integer core restore already PASS. Requires original pinned Mathlib plus accepted integer core from 10d77baf19089de1b7fd4b43f0f5836252d7e10b. Restore by base64 -d, extract and verify SHA256SUMS, use same toolchain and original LEAN_PATH plus restored core and ZMod directories, run leanchecker ReciprocalZModBinding and ZModImportCheck.lean. Keep local /workspace/b-f043-reciprocity-zmod-r2-20261210.J1pOuq.

Next necessary phase source ReciprocalPairPhase.lean commit 9dde9d410c72bba04967cc1a99536fa4ff8137f1 blob 8652b41def9f376796dde4990f5639637995e5d7, exact readback, no forbidden tokens, NOT compiled. Reuses accepted integer and ZMod equations and pinned Mathlib/Data/ ZMod Basic dependencies, actual Mathlib/Analysis/SpecialFunctions/Complex/CircleAddChar.lean at e4c91783ca8e6a7c693ae624ade32fd22d4e43c1 blob c547e9ed5e1b909db83e3f3ede0c97c5bf5bf820 lines 83–90 ZMod.stdAddChar_coe (j : Int) = exp(2*pi*I*j/N). No full Fourier import needed. Derive exact phase with C=A(x-y) and L(-Cj)=C-qCt, divide by Lq then Complex.exp_add. No new external premise. Actual q,L, B,B' and t,j,x,y bindings from 5c9eaab audit. New source staged diagnostic task 7ba8f9fb8fd14e03b1b35f6998f2e6db status {"task_id":"7ba8f9fb8fd14e03b1b35f6998f2e6db","state":"running","cwd":"/workspace","timeout_seconds":115,"cpus":2,"memory_mib":6000,"created":1796880317.095561,"started":1796880345.4467435,"ended":null,"exit_code":null,"cancel":0,"truncated":0}: exact accepted object and source hashes, import-only prewarm55s then strict45s, total115s,2cpu6000MiB. No claim of elaboration until receipt. Main skill reread. New independently accepted local declarations +1, certified finite coverage 0, S1/frozen formula closures 0. Remaining actual phase, sharp reciprocal prefix, variation and gcd aggregation, second moment and original smoothing consumers. F041/F043 OPEN; no new external inputs, no scope expansion or A/C/G19 changes.