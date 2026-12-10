# F043 — actual off-diagonal physical pair interval bound

Baseline c5e7eaff3e6f4c5dc9420cc3d417bde62bff38d0; S1 b=3/4 hUpper; frozen F041/F043 and S2 unchanged. Exact local consumer in MIDDLE_FREQUENCY_MODULUS_RECIPROCITY_PAYMENT_20261210.md sections 1–3, fixed original .12/.32/.56 row, .5977–.5978 modulus band. No enlarged family claim.

New necessary declaration ImbalancedChen.Part3.norm_reciprocalPhysicalPair_Ioc_le, source ReciprocalPhysicalPairBound.lean. Actual d,n,n',N,k, l,u, d,n,n'>0, n!=n', l<u. Define physical pair as literal double coprimality masked ZMod stdAddChar of N*k times inverse(d*n)-inverse(d*n'), with zero extension at q=0 (never reached in Ioc l u). Let L=lcm(d*n,d*n'), C=N*k*(n'/g-n/g), g=gcd(n,n'). From positive d,n,n' and distinct n,n', prove L>=2 via both factors dividing L and n<=d*n, n'<=d*n'. Apply already accepted reciprocal_actual_pair_masked_phase pointwise on q in Ioc, preserving all original masks, and sum_congr. Then exact norm_weighted_reciprocal_Ioc_le. No independent choice of common modulus or numerator and no additional mathematical input. Reuses both accepted objects in /workspace/b-f043-weighted-mask-r2-20261210.Sub7WZ, checks SHA256. The new def is the actual finite pair summand needed by the second moment, not a generic replacement row bank.

Source commit 25ef92d5c876fdd48df2e8f7b71bc4f71a76956c blob 2812fe95d98365610670d0e80ccdbd98c5f81e95. First strict attempt reached axiom audit without math errors but failed only two proposition-local instance style lints. Fix only haveI to have for NeZero L and letI to let for local NeZero q in proof (the definition's letI unchanged). Corrected source commit 1c0f933e6025fd1b467b8747bee55db12ff847b4 blob cd76410dc684728321dc81fade728ab9544857dc exact readback. Strict flags retained, no dependency rebuild.


Task 86e1134e11aa4788bca450ee1fe98aeb: {"task_id":"86e1134e11aa4788bca450ee1fe98aeb","state":"failed","cwd":"/workspace","timeout_seconds":190,"cpus":2,"memory_mib":6000,"created":1796888063.3693023,"started":1796888063.3775115,"ended":1796888067.5915265,"exit_code":1,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-physical-pair-bound-20261210.jONAdE
/workspace/b-f043-weighted-mask-r2-20261210.Sub7WZ/WeightedReciprocalPrefixCandidate.olean: OK
/workspace/b-f043-weighted-mask-r2-20261210.Sub7WZ/ReciprocalActualMaskedPairPhase.olean: OK
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/b-f043-weighted-mask-r2-20261210.Sub7WZ/WeightedReciprocalPrefixCandidate.olean
/workspace/b-f043-weighted-mask-r2-20261210.Sub7WZ/ReciprocalActualMaskedPairPhase.olean
PHASE_STRICT
ReciprocalPhysicalPairBound.lean:44:2: error: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
ReciprocalPhysicalPairBound.lean:61:4: error: Try this: 
  letI̵

The goal is a proposition, so `let` is preferred over `letI`.
The difference between `let` and `letI` is that `letI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
'ImbalancedChen.Part3.norm_reciprocalPhysicalPair_Ioc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
Command exited with non-zero status 1
	Command being timed: "timeout 65s lean -DElab.async=false -DwarningAsError=true -o ReciprocalPhysicalPairBound.olean -i ReciprocalPhysicalPairBound.ilean ReciprocalPhysicalPairBound.lean"
	User time (seconds): 2.64
	System time (seconds): 1.13
	Percent of CPU this job got: 92%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:04.09
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3671572
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 661
	Minor (reclaiming a frame) page faults: 97647
	Voluntary context switches: 1862
	Involuntary context switches: 19
	Swaps: 0
	File system inputs: 125584
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1

```

Task 5b4ec522e4e0499baa232ee9cb602c93: {"task_id":"5b4ec522e4e0499baa232ee9cb602c93","state":"queued","cwd":"/workspace","timeout_seconds":190,"cpus":2,"memory_mib":6000,"created":1796888104.5617313,"started":null,"ended":null,"exit_code":null,"cancel":0,"truncated":0}
```
(no output at checkpoint)
```

Corrected task uses first run's verified LEAN_PATH, strict65s, kernel60s, reimport45s, total190s. No acceptance without successful actual receipt.

Next indispensable aggregate, not an additional generic theorem: sum actual non-diagonal pair bound over original retained n,n' in the same physical interval I⊆Icc 1 U, with |f(n)|≤1. For uniform variation V and uniform nonzero cost B, obtained from actual row scales, the pair-norm sum is at most V*(|I|^2*B + (u-l)*U*(tau(N*abs k)*(1+log U))^2). The zero term uses nonnegative subset inclusion into the original accepted reciprocal_actual_signed_zero_gcd_sum_log_le (source blob 0a476f2e1b129ab58bf2e0baff7ed0bf34092526, object SHA256 8741dd23dae95fb60a3dee5df903ce062b5d21d45ed630cfb06f34c60713959f at /workspace/b-f043-signed-log-budget-20261210.aqZR86). The existing zero bound includes diagonal terms in the majorant, which is safe but must not be counted as signed diagonal cancellation. Variation and B still require actual row uniform estimates; finite pair majorization and exact squared expansion not yet formalized. No claim of global F043 or whole row closure.

Terminal delta: S1/F043 | actual off-diagonal physical pair | literal modulus second moment | before accepted weighted estimate and mask not yet connected to actual interval sum | reuse two kernel-verified statements | after exact pair source and targeted strict lint repair submitted; see actual receipt | new certified finite coverage 0; full S1/frozen formula closures 0 | remaining strict pair acceptance, sum over actual retained pairs, diagonal/square expansion, physical scale budgets, owner return | F041/F043 OPEN. No A/C/G19 edits or new assumptions. Main skill read, prior reuse calibration retained.