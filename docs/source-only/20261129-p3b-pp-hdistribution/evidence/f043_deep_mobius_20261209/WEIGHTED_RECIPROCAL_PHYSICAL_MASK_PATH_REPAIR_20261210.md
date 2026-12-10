# F043 — physical pair mask and accepted dependency-path repair

Baseline bda60a41d8cf71d1666dc276f500969fd314c08f, S1 b=3/4 hUpper; frozen F041/F043 and S2 unchanged. Prior weighted source e1e137ae1c68ca01eef357fd931c3692dbebe9b7 blob 6170a18b9c886ab01230c12d6c7166487e7ed79d. Strict task failed at unknown module prefix ReciprocalCommonDenominator, before proof elaboration, despite accepted direct dependencies matching SHA256. Existing accepted integer core directory /workspace/b-f043-reciprocity-integer-core-r2-20261210.yZyrXJ object b145b8b865cde891d43842f01279a97f162c22e4b5b8f5d4148c4b356574b03a, prior strict/kernel/import evidence in RECIPROCAL_COMMON_DENOMINATOR_ACCEPTANCE_20261210.md. Fix only LEAN_PATH for both targets. No accepted dependency recompiled. Cancelled own queued mask job before it started because it shared the missing path; no user/other jobs touched.

New exact physical pair mask source commit 3ee026fd820f63278cfc5ab4cf5d2547838b2533 blob 38d3e6ca0e553c38acbae6095bd73b7076a3ebbe readback equality. Statement reciprocal_actual_pair_masked_phase uses q with NeZero, d,n,n' positive, literal L=lcm(d*n,d*n'), C=N*k*(n'/g-n/g). Original double coprimality mask equivalent to IsUnit (q : ZMod L) by dvd_lcm_left/right, lcm_dvd_mul and Nat.Coprime; inside mask apply accepted reciprocal_actual_pair_phase and commute product, outside both zero. Reuses pinned reciprocalPhase in LiLiuPrereqFouvryCompletion, no change in signs, frequency or modulus. This is a necessary physical instantiation in the already locked middle-frequency second moment, not extra generalized arithmetic theory. New masked source independent of weighted bound, both needed by actual consumer. Original physical family and .12 row restriction maintained.


Task 72692a964fde46e488badddc89422322: {"task_id":"72692a964fde46e488badddc89422322","state":"failed","cwd":"/workspace","timeout_seconds":225,"cpus":2,"memory_mib":7000,"created":1796887477.7112002,"started":1796887704.8468914,"ended":1796887707.3352604,"exit_code":1,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-weighted-prefix-20261210.iaEFVf
SOURCE_BLOB 6170a18b9c886ab01230c12d6c7166487e7ed79d
/workspace/b-f043-narrow-prefix-20261210.QvWXZY/SharpReciprocalPrefixNarrowCandidate.olean: OK
/workspace/b-f043-phase-variation-r3-20261210.sqdqTl/ReciprocalPhaseVariation.olean: OK
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/b-f043-narrow-prefix-20261210.QvWXZY/SharpReciprocalPrefixNarrowCandidate.olean
/workspace/b-f043-phase-variation-r3-20261210.sqdqTl/ReciprocalPhaseVariation.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Algebra/BigOperators/Module.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Algebra/BigOperators/Intervals.olean
PHASE_STRICT
WeightedReciprocalPrefixCandidate.lean:1:0: error: unknown module prefix 'ReciprocalCommonDenominator'

No directory 'ReciprocalCommonDenominator' or file 'ReciprocalCommonDenominator.olean' in the search path entries:
/workspace/b-f043-weighted-prefix-20261210.iaEFVf
/workspace/b-f043-narrow-prefix-20261210.QvWXZY
/workspace/b-f043-narrow-fourier-r2-20261210.VQinOe
/workspace/b-f043-narrow-zero-20261210.Pfj1kj
/workspace/b-f043-phase-variation-r3-20261210.sqdqTl
/workspace/b-f043-reciprocal-phase-r4-20261210.Asd7ac
/workspace/b-f043-reciprocity-zmod-r2-20261210.J1pOuq
/workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-all16-pushforward-20261203-hIgFZD/full87_short_lib
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/LeanSearchClient/.lake/build/lib/lean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/Qq/.lake/build/lib/lean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/aesop/.lake/build/lib/lean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/batteries/.lake/build/lib/lean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/importGraph/.lake/build/lib/lean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/plausible/.lake/build/lib/lean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/proofwidgets/.lake/build/lib/lean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/additional/workspace/p2-private-20261124/.lake/p2-private/native-cache/staged-45362510169/active/lib
/workspace/p2-migration-20261207/restored/fs/workspace/line-b-phase1-upper-density-20261202-b4/external-overlay/lib
/workspace/p2-migration-20261207/restored/fs/workspace/p31-isolated-dependencies-20261127/goldbach/.lake/build/lib/lean
/opt/lean/lib/lean
Command exited with non-zero status 1
	Command being timed: "timeout 100s lean -DElab.async=false -DwarningAsError=true -o WeightedReciprocalPrefixCandidate.olean -i WeightedReciprocalPrefixCandidate.ilean WeightedReciprocalPrefixCandidate.lean"
	User time (seconds): 0.54
	System time (seconds): 1.46
	Percent of CPU this job got: 85%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:02.34
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1131004
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 179
	Minor (reclaiming a frame) page faults: 37257
	Voluntary context switches: 232
	Involuntary context switches: 13
	Swaps: 0
	File system inputs: 22008
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1

```

Task 82e05ec6fc2a434fb911f997802bda26: {"task_id":"82e05ec6fc2a434fb911f997802bda26","state":"cancelled","cwd":"/workspace","timeout_seconds":190,"cpus":2,"memory_mib":6000,"created":1796887724.9823585,"started":null,"ended":1796887781.4814217,"exit_code":null,"cancel":1,"truncated":0}
```
(no output at checkpoint)
```

Task 486895cf680449e4a5af4b92b1cbf5e0: {"task_id":"486895cf680449e4a5af4b92b1cbf5e0","state":"succeeded","cwd":"/workspace","timeout_seconds":305,"cpus":2,"memory_mib":7000,"created":1796887813.2088509,"started":1796887835.3511736,"ended":1796887859.351935,"exit_code":0,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-weighted-mask-r2-20261210.Sub7WZ
/workspace/b-f043-reciprocity-integer-core-r2-20261210.yZyrXJ/ReciprocalCommonDenominator.olean: OK
/workspace/b-f043-narrow-prefix-20261210.QvWXZY/SharpReciprocalPrefixNarrowCandidate.olean: OK
/workspace/b-f043-phase-variation-r3-20261210.sqdqTl/ReciprocalPhaseVariation.olean: OK
/workspace/b-f043-actual-pair-phase-r2-20261210.lyrPAx/ReciprocalActualPairPhase.olean: OK
PHASE_STRICT WeightedReciprocalPrefixCandidate
'ImbalancedChen.P3BSharpTwoLongMellin.norm_weighted_reciprocal_Ioc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
	Command being timed: "timeout 70s lean -DElab.async=false -DwarningAsError=true -o WeightedReciprocalPrefixCandidate.olean -i WeightedReciprocalPrefixCandidate.ilean WeightedReciprocalPrefixCandidate.lean"
	User time (seconds): 5.72
	System time (seconds): 1.76
	Percent of CPU this job got: 95%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:07.83
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3699736
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 1186
	Minor (reclaiming a frame) page faults: 110991
	Voluntary context switches: 1773
	Involuntary context switches: 43
	Swaps: 0
	File system inputs: 241096
	File system outputs: 424
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
STRICT_PASS WeightedReciprocalPrefixCandidate
4747a1f602da85922cd098de77a861e825779a9e0622b6298bd854c87145853a  WeightedReciprocalPrefixCandidate.lean
737cd0d9988ed63f49cdcf99efa6b1c1028ff1492417e17ecf89a1e605923036  WeightedReciprocalPrefixCandidate.olean
64cd3ce5297a571d1b511c8d141f57bf0962e52eeeac2664773d46c96ad16996  WeightedReciprocalPrefixCandidate.ilean
PHASE_KERNEL WeightedReciprocalPrefixCandidate
	Command being timed: "timeout 50s leanchecker WeightedReciprocalPrefixCandidate"
	User time (seconds): 1.51
	System time (seconds): 4.53
	Percent of CPU this job got: 97%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:06.18
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3272076
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 0
	Minor (reclaiming a frame) page faults: 71407
	Voluntary context switches: 622
	Involuntary context switches: 30
	Swaps: 0
	File system inputs: 6192
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
KERNEL_PASS WeightedReciprocalPrefixCandidate
PHASE_STRICT ReciprocalActualMaskedPairPhase
'ImbalancedChen.Part3.reciprocal_actual_pair_masked_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
	Command being timed: "timeout 70s lean -DElab.async=false -DwarningAsError=true -o ReciprocalActualMaskedPairPhase.olean -i ReciprocalActualMaskedPairPhase.ilean ReciprocalActualMaskedPairPhase.lean"
	User time (seconds): 1.77
	System time (seconds): 1.10
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:02.88
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3523708
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 3
	Minor (reclaiming a frame) page faults: 100088
	Voluntary context switches: 153
	Involuntary context switches: 13
	Swaps: 0
	File system inputs: 600
	File system outputs: 160
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
STRICT_PASS ReciprocalActualMaskedPairPhase
045e88100dcbed1c4afb4295d4905eb05eb7c5a332a623aa3fc1b9eb5a0b0185  ReciprocalActualMaskedPairPhase.lean
5c609623d75b4cf5cdeaae28894da477ee918ff94e22e4d64fef168e7c9a3ee1  ReciprocalActualMaskedPairPhase.olean
29dc8b09d53c4055eb1b3c4952ad09ee04aec54f1af38a25bb0c86dcfdcd9622  ReciprocalActualMaskedPairPhase.ilean
PHASE_KERNEL ReciprocalActualMaskedPairPhase
	Command being timed: "timeout 50s leanchecker ReciprocalActualMaskedPairPhase"
	User time (seconds): 1.31
	System time (seconds): 3.81
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:05.14
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3139916
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 0
	Minor (reclaiming a frame) page faults: 69127
	Voluntary context switches: 17
	Involuntary context switches: 40
	Swaps: 0
	File system inputs: 0
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
KERNEL_PASS ReciprocalActualMaskedPairPhase
ImbalancedChen.P3BSharpTwoLongMellin.norm_weighted_reciprocal_Ioc_le (L l u : ℕ) [NeZero L] (hL : 2 ≤ L) (C : ℤ)
  (hlu : l < u) :
  ‖∑ q ∈ Finset.Ioc l u,
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑C / (↑L * ↑q)) *
          MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.reciprocalPhase L (-C) ↑q‖ ≤
    (1 + 2 * Real.pi * |↑C| / ↑L / ↑(l + 1)) *
      (2 * ↑L.divisors.card ^ 2 * √↑L * (1 + Real.log ↑L) + ↑(u - l) / ↑L * ↑(L.gcd C.natAbs))
'ImbalancedChen.P3BSharpTwoLongMellin.norm_weighted_reciprocal_Ioc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
ImbalancedChen.Part3.reciprocal_actual_pair_masked_phase (q d n n' N : ℕ) [NeZero q] (k : ℤ) (hd : 0 < d) (hn : 0 < n)
  (hn' : 0 < n') :
  have g := n.gcd n';
  have a := n / g;
  have b := n' / g;
  let L := (d * n).lcm (d * n');
  have C := ↑N * k * (↑b - ↑a);
  (if (d * n).Coprime q ∧ (d * n').Coprime q then ZMod.stdAddChar (↑(↑N * k) * ((↑(d * n))⁻¹ - (↑(d * n'))⁻¹)) else 0) =
    Complex.exp (2 * ↑Real.pi * Complex.I * ↑C / (↑L * ↑q)) *
      MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.reciprocalPhase L (-C) ↑q
'ImbalancedChen.Part3.reciprocal_actual_pair_masked_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
IMPORT_PASS

```

Corrected task 486895cf680449e4a5af4b92b1cbf5e0 uses exact Git source hashes and four accepted supplier SHA256 checks, one target at a time, strict warning-as-error 70s and independent kernel50s each, final combined reimport45s if both pass. Both sources unchanged from committed blobs, 2cpu7000MiB, total305s. Do not count queued or partial status as accepted. Next read receipt, fix first actual diagnostic only; then integrate sum over Ioc and use L>=2 for distinct positive n,n', and actual pair/zero budget. No broad rebuild, no repeated heavy import, no new external input. No A/C/G19 edits.

Terminal delta: S1/F043 | actual weighted reciprocal prefix + literal pair mask | fixed actual modulus second moment | before weighted strict pending and mask missing | reuse accepted sharp, variation, common denominator, actual pair phase | after missing path identified and repaired in submitted command, mask source added; actual receipt above | new certified numerical coverage 0; S1/frozen formula closures 0 | remaining strict weighted/mask acceptance, exact off-diagonal aggregate, diagonal and owner return | F041/F043 OPEN. Main skill read; prior reuse calibration retained.