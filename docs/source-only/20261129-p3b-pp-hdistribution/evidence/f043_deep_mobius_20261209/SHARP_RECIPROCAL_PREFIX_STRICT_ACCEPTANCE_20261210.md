# F043 — strict acceptance of the literal sharp reciprocal prefix through narrow imports

Baseline e11ead8b36efddfa349786a630b21446e70d7de0. S1 hUpper b=3/4; frozen S2/F041/F043 unchanged. Actual goal ImbalancedChen.Part3.norm_reciprocal_Ioc_le, not a new alternative analytic route. Prior full import timed out twice (180.52s,181.97s); exact original zero mode already accepted. First isolated nonzero Fourier replay failed solely due to unnecessarySeqFocus lint at line 387; no mathematical goal error. Fix only "congr 1 <;> ring" to "congr 1 ; ring"; strict warnings remain enabled. Both sum_sharpCoeff_norm_mul_divisorWeight_le and intervalResidues_eq_centered_add strict/kernel/import PASS, with fully qualified foundational axioms on reimport. Original mathematical statements preserved. No new hypothesis.

Exact source adapter commit 2916c79023ea23a936b5e6b346efb87317a48c3c, blob baf32c96edc0396f77352e5853977b96360b8f73. Original candidate blob 368b72e37e3ac2019d65555307d8b080f63de0d9; unchanged public theorem statement and proof body. Change only imports/private lookup to the verified narrow modules and relocate exact original private norm_completeKloosterman_le_divisor_weight from Part3CompletedReciprocalWeil.lean blob 43c2ce0883694f1c5230de154be551c4a8d64589 lines 71–95. No new math input or version change. The public prefix proof strictly compiles in 8.32s, independent leanchecker 7.04s, reimport and axioms PASS. Exact interval (l,u] including reversed/empty and lengths larger than q, signed a, q>=2, precise Ramanujan zero term retained. Isolated narrow modules must not be imported simultaneously with duplicate original public declarations; not yet production integration.


Task 56425c62a6a942799128430e334f291f: {"task_id":"56425c62a6a942799128430e334f291f","state":"failed","cwd":"/workspace","timeout_seconds":180,"cpus":2,"memory_mib":7000,"created":1796886802.063148,"started":1796886898.7525501,"ended":1796886909.8500984,"exit_code":1,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-narrow-fourier-20261210.0yGvvE
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Fourier/ZMod.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/NumberTheory/Harmonic/Bounds.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Algebra/Ring/GeomSum.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Tactic.olean
PHASE_STRICT
SharpFourierCoefficientReplay.lean:387:12: error: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'_private.SharpFourierCoefficientReplay.0.ImbalancedChen.P3BSharpTwoLongCompletion.sum_sharpCoeff_norm_mul_divisorWeight_le' depends on axioms: [propext,
 choice,
 Quot.sound]
'_private.SharpFourierCoefficientReplay.0.ImbalancedChen.P3BSharpTwoLongCompletion.intervalResidues_eq_centered_add' depends on axioms: [propext,
 choice,
 Quot.sound]
Command exited with non-zero status 1
	Command being timed: "timeout 100s lean -DElab.async=false -DwarningAsError=true -o SharpFourierCoefficientReplay.olean -i SharpFourierCoefficientReplay.ilean SharpFourierCoefficientReplay.lean"
	User time (seconds): 8.28
	System time (seconds): 2.20
	Percent of CPU this job got: 95%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:11.02
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3668968
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 1470
	Minor (reclaiming a frame) page faults: 130274
	Voluntary context switches: 2846
	Involuntary context switches: 54
	Swaps: 0
	File system inputs: 312176
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1

```

Task 1bb91e6a6b8841e9acd7bb5456247925: {"task_id":"1bb91e6a6b8841e9acd7bb5456247925","state":"succeeded","cwd":"/workspace","timeout_seconds":225,"cpus":2,"memory_mib":7000,"created":1796886958.3400586,"started":1796887012.128985,"ended":1796887065.2795138,"exit_code":0,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-narrow-fourier-r2-20261210.VQinOe
ORIGINAL_LINE_387     congr 1 <;> ring
FIXED_LINE_387     congr 1 ; ring
--- /workspace/b-f043-narrow-fourier-20261210.0yGvvE/SharpFourierCoefficientReplay.lean	2026-12-10 15:14:58.785307478 +0800
+++ SharpFourierCoefficientReplay.lean	2026-12-10 15:16:52.258590036 +0800
@@ -384,7 +384,7 @@
   simp only [mul_ite, mul_one, mul_zero, sharpMode]
   rw [sum_eq_single (n : ZMod q)]
   · rw [if_pos rfl]
-    congr 1 <;> ring
+    congr 1 ; ring
   · intro x _ hx
     exact if_neg hx.symm
   · simp
PHASE_STRICT
'_private.SharpFourierCoefficientReplay.0.ImbalancedChen.P3BSharpTwoLongCompletion.sum_sharpCoeff_norm_mul_divisorWeight_le' depends on axioms: [propext,
 choice,
 Quot.sound]
'_private.SharpFourierCoefficientReplay.0.ImbalancedChen.P3BSharpTwoLongCompletion.intervalResidues_eq_centered_add' depends on axioms: [propext,
 choice,
 Quot.sound]
	Command being timed: "timeout 100s lean -DElab.async=false -DwarningAsError=true -o SharpFourierCoefficientReplay.olean -i SharpFourierCoefficientReplay.ilean SharpFourierCoefficientReplay.lean"
	User time (seconds): 15.24
	System time (seconds): 24.79
	Percent of CPU this job got: 102%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:39.19
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3692988
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 590
	Minor (reclaiming a frame) page faults: 132350
	Voluntary context switches: 1896
	Involuntary context switches: 180
	Swaps: 0
	File system inputs: 114848
	File system outputs: 2584
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
STRICT_PASS
d1f7c7c20160841bd992722dccdb63b805e124af099c3c25bef4f5ce82bfc707  SharpFourierCoefficientReplay.lean
d4a681f2827ac1e7b9977f66caefe68c123f9c3e81082ce16fd3b7d9f98aec08  SharpFourierCoefficientReplay.olean
5ac74d5cced237613b5ba4945f1fb8e882df53e01671ad98e593dbe06d644baa  SharpFourierCoefficientReplay.ilean
PHASE_KERNEL
	Command being timed: "timeout 60s leanchecker SharpFourierCoefficientReplay"
	User time (seconds): 1.86
	System time (seconds): 4.22
	Percent of CPU this job got: 93%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:06.50
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3235976
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 28
	Minor (reclaiming a frame) page faults: 72686
	Voluntary context switches: 2585
	Involuntary context switches: 43
	Swaps: 0
	File system inputs: 28664
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
KERNEL_PASS
'_private.SharpFourierCoefficientReplay.0.ImbalancedChen.P3BSharpTwoLongCompletion.sum_sharpCoeff_norm_mul_divisorWeight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.SharpFourierCoefficientReplay.0.ImbalancedChen.P3BSharpTwoLongCompletion.intervalResidues_eq_centered_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
IMPORT_PASS

```

Task 891194ea4cd8435391367c3efbd75b26: {"task_id":"891194ea4cd8435391367c3efbd75b26","state":"succeeded","cwd":"/workspace","timeout_seconds":225,"cpus":2,"memory_mib":7000,"created":1796887116.1341755,"started":1796887116.1413798,"ended":1796887135.905742,"exit_code":0,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-narrow-prefix-20261210.QvWXZY
SOURCE_BLOB baf32c96edc0396f77352e5853977b96360b8f73
/workspace/b-f043-narrow-fourier-r2-20261210.VQinOe/SharpFourierCoefficientReplay.olean: OK
/workspace/b-f043-narrow-zero-20261210.Pfj1kj/ReciprocalZeroFrequencyReplay.olean: OK
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/b-f043-narrow-fourier-r2-20261210.VQinOe/SharpFourierCoefficientReplay.olean
/workspace/b-f043-narrow-zero-20261210.Pfj1kj/ReciprocalZeroFrequencyReplay.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/batteries/.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.olean
PHASE_STRICT
'ImbalancedChen.Part3.norm_reciprocal_Ioc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
	Command being timed: "timeout 100s lean -DElab.async=false -DwarningAsError=true -o SharpReciprocalPrefixNarrowCandidate.olean -i SharpReciprocalPrefixNarrowCandidate.ilean SharpReciprocalPrefixNarrowCandidate.lean"
	User time (seconds): 6.70
	System time (seconds): 1.46
	Percent of CPU this job got: 98%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:08.32
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3705952
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 22
	Minor (reclaiming a frame) page faults: 109752
	Voluntary context switches: 466
	Involuntary context switches: 42
	Swaps: 0
	File system inputs: 5984
	File system outputs: 512
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
STRICT_PASS
04008d42d1090d79bca85b42f6b5136a421960e4f30e7399d4d36e0f8549a7ce  SharpReciprocalPrefixNarrowCandidate.lean
f5a481338fca74eed3604031b5988df91ce56e07c4734af1a04019ea3e3f10a0  SharpReciprocalPrefixNarrowCandidate.olean
ac2017af980a4afa070b6859e9e9244de0fb5944a45885784f1505634264300d  SharpReciprocalPrefixNarrowCandidate.ilean
PHASE_KERNEL
	Command being timed: "timeout 60s leanchecker SharpReciprocalPrefixNarrowCandidate"
	User time (seconds): 1.85
	System time (seconds): 5.06
	Percent of CPU this job got: 98%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:07.04
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3272356
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 0
	Minor (reclaiming a frame) page faults: 73265
	Voluntary context switches: 101
	Involuntary context switches: 40
	Swaps: 0
	File system inputs: 680
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
KERNEL_PASS
ImbalancedChen.Part3.norm_reciprocal_Ioc_le (q : ℕ) [NeZero q] (hq : 2 ≤ q) (a : ℤ) (l u : ℕ) :
  ‖∑ n ∈ Finset.Ioc l u, MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.reciprocalPhase q a ↑n‖ ≤
    2 * ↑q.divisors.card ^ 2 * √↑q * (1 + Real.log ↑q) + ↑(u - l) / ↑q * ↑(q.gcd a.natAbs)
'ImbalancedChen.Part3.norm_reciprocal_Ioc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
IMPORT_PASS

```

## Object archival

Nonzero replay ZIP 425690 bytes SHA256 ab6371e7b284e15e58e5cccaf5d80173000470ad98a759678dcd1c530585c00a, archive task cba89d5ce1a24862938e0b48a1bd8bd1 succeeded, source/objects hash check; GitHub Base64 archive commit 810123a67a25c25be1386688d9c4d0a5f2b4449a blob c58e20736dcd4b69d14aeb3186898741293f96e7 exact readback. Prefix ZIP 85830 bytes SHA256 8ba49208d133fd56f674be5011b778d6d56f7cea4c902b8a31ce326bf645a3a4, archive task 8f67f51cb8074c43a6ecca1370816831 succeeded; GitHub commit e4cfd3ae691272e43e5e6bc9d468fbfa33195303 blob 1216ef0f4eb34372ededeb30a6384450f9e5023e exact readback. Prior zero replay archive 4241e81cd0e751c667c5fce6e1a33bebe5161ca2. These are incremental repository archives, not Release Assets or independent clean restore evidence. Restore using base64 -d then sha256sum and unzip into isolated module directories on LEAN_PATH, with existing pinned Mathlib/Weil dependencies. Preserve the last usable original and isolated caches. No new finite numerical coverage.

## Terminal delta
S1/F043 | actual sharp reciprocal prefix | actual common-modulus second moment | before nonzero strict lint failure, zero accepted, full import blocked | reuse original Fourier, ordinary Weil and Ramanujan, accepted zero replay | after nonzero two necessary declarations strict/kernel/import PASS, exact prefix strict/kernel/import PASS, both actual objects archived | newly verified necessary local statements 3 (two prior proof replays, one exact candidate integration), new certified finite coverage 0 | remaining exact Abel weighted sum, physical pair second moment including zero budget, owner return and other F043 obligations | S1/frozen F formula closures 0 | next use original weighted_Ioc_prefix_bound with already accepted reciprocal_phase_Ioc_variation_le and exact prefix. No duplicate Abel proof; if private historical heavy import blocks, isolate exact body only. F041/F043 OPEN, no A/C/G19 edits, no change of original bounds or external input. Main and audit skills read; earlier reuse calibration retained.