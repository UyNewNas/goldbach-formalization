# F043 — signed log acceptance and original Weil audit
Baseline fc4519ca94cc80c4c70ad79083754f8cf1e94889. S1 hUpper b=3/4; frozen S2/F041/F043 unchanged. Accepted reciprocal_actual_signed_zero_gcd_sum_log_le source f6cd250c3f1f9b1692eff008b6999f0f0e72f73e blob 0a476f2e1b129ab58bf2e0baff7ed0bf34092526. Strict46.97s, independent checker21.55s, import and foundational axiom audit passed. Actual signed numerator C=Nk(b-a), exact common L, sum gcd(L,abs C)/L <= U*(tau(N*abs k)*(1+log U))^2. All finite signed zero arithmetic and log application now verified; downstream divisor-subpower and full second moment not yet verified. No additional zero arithmetic lemma needed. Preserve /workspace/b-f043-signed-log-budget-20261210.aqZR86; packaging task 59bc547ed7184afd8cd31ff2eeb75e2c submitted, archive upload/readback still pending at checkpoint, not claim persisted until actual receipt.

Original CompleteWeil independent import and axiom audit exit0 in 17.21s. Both completeKloosterman_weil and completeKloosterman_weil_zmod foundational axioms only. Selected cached object SHA256 8db380a13852ab07f636aa426bfa464265d7d611fc7d60110bb11114759f787b, full87_short_lib restored path in receipt. Source pinned upstream already located in previous checkpoint, but no matching local source found by narrow ancestor search. No fresh independent leanchecker or source-to-object rebuild for Weil, so this is actual cached import/axiom audit, not a fresh complete proof acceptance. Heavy P3BSharpTwoLongCompletion path timed out180.52s. Narrow import succeeds, so use existing upstream provider and isolate remaining DFT/zero suppliers; do not repeat heavy import or infer precise causal module from timing alone.

Next Abel variation source audit: pinned Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1 Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean blob 660b110661726dd7fa50c4b3118bde5e4c71a423 lines260–265 Real.norm_exp_I_mul_ofReal_sub_one_le, norm(exp(I*x)-1)<=norm x. For actual f(q)=exp(2pi I C/(Lq)), factor f(q+1)-f(q) by unit norm f(q), use exact phase difference and bound each by 2pi |C|/L*(1/q-1/(q+1)). Telescope over Ioc l (u-1), l>=1,u>l; endpoint norm=1, variation <= 1+2pi|C|/(L*(l+1)), which gives original 1+O(|C|/(LQ)) budget. Reuse existing P3BSharpTwoLongMellin.intervalVariation and weighted_Ioc_prefix_bound, not new derivative theorem. This is source-level derivation, no new Lean candidate or new compile task submitted this round beyond archive. Actual phase/prefix application remains open.

Task 6379835d62ae4f0f899cc3f09882cd90: {"task_id":"6379835d62ae4f0f899cc3f09882cd90","state":"succeeded","cwd":"/workspace","timeout_seconds":375,"cpus":2,"memory_mib":6000,"created":1796884486.2400615,"started":1796884781.9970202,"ended":1796884858.8544064,"exit_code":0,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-signed-log-budget-20261210.aqZR86
/workspace/b-f043-zero-gcd-log-r2-20261210.mTST9i/ReciprocalZeroGcdLogBudget.olean: OK
/workspace/b-f043-signed-zero-gcd-20261210.OPS0rT/ReciprocalSignedZeroGcdSum.olean: OK
PHASE_STRICT
'ImbalancedChen.Part3.reciprocal_actual_signed_zero_gcd_sum_log_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
	Command being timed: "timeout 180s lean -DElab.async=false -DwarningAsError=true -o ReciprocalSignedZeroGcdLogBudget.olean -i ReciprocalSignedZeroGcdLogBudget.ilean ReciprocalSignedZeroGcdLogBudget.lean"
	User time (seconds): 6.26
	System time (seconds): 37.81
	Percent of CPU this job got: 93%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:46.97
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3070916
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 2961
	Minor (reclaiming a frame) page faults: 109821
	Voluntary context switches: 4252
	Involuntary context switches: 159
	Swaps: 0
	File system inputs: 706848
	File system outputs: 128
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
d80099733028fead911e10ee72377a78cc29e4c3fe7b44ef94b1186687d6a490  ReciprocalSignedZeroGcdLogBudget.lean
8741dd23dae95fb60a3dee5df903ce062b5d21d45ed630cfb06f34c60713959f  ReciprocalSignedZeroGcdLogBudget.olean
6c42cd5138295c0aae0f420a0e71fabed96efd30599a21202bede5d924c06e01  ReciprocalSignedZeroGcdLogBudget.ilean
STRICT_PASS
PHASE_KERNEL
	Command being timed: "timeout 120s leanchecker ReciprocalSignedZeroGcdLogBudget"
	User time (seconds): 4.39
	System time (seconds): 15.61
	Percent of CPU this job got: 92%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:21.55
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 2722988
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 23
	Minor (reclaiming a frame) page faults: 73257
	Voluntary context switches: 13060
	Involuntary context switches: 109
	Swaps: 0
	File system inputs: 138872
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
ImbalancedChen.Part3.reciprocal_actual_signed_zero_gcd_sum_log_le (d N U : ℕ) (k : ℤ) (hd : 0 < d) (hN : 0 < N)
  (hk : k ≠ 0) :
  (∑ n ∈ Finset.Icc 1 U,
      ∑ n' ∈ Finset.Icc 1 U,
        have g := n.gcd n';
        have a := n / g;
        have b := n' / g;
        have L := (d * n).lcm (d * n');
        have C := ↑N * k * (↑b - ↑a);
        ↑(L.gcd C.natAbs) / ↑L) ≤
    ↑U * (↑(N * k.natAbs).divisors.card * (1 + Real.log ↑U)) ^ 2
'ImbalancedChen.Part3.reciprocal_actual_signed_zero_gcd_sum_log_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
KERNEL_IMPORT_PASS

```

Task 7c792797b76d42338b020d922321610f: {"task_id":"7c792797b76d42338b020d922321610f","state":"succeeded","cwd":"/workspace","timeout_seconds":145,"cpus":2,"memory_mib":6000,"created":1796884741.0091753,"started":1796884934.4114056,"ended":1796884951.7813232,"exit_code":0,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-weil-supplier-audit-20261210.qszLGQ
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-all16-pushforward-20261203-hIgFZD/full87_short_lib/MathlibNt/AnalyticNumberTheory/LargeSieve/LiLiuPrereqFouvryCompleteWeil.olean
PHASE_OBJECT
SELECTED /workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-all16-pushforward-20261203-hIgFZD/full87_short_lib/MathlibNt/AnalyticNumberTheory/LargeSieve/LiLiuPrereqFouvryCompleteWeil.olean
OBJECT_SHA256 8db380a13852ab07f636aa426bfa464265d7d611fc7d60110bb11114759f787b
PHASE_NARROW_IMPORT_AXIOMS
MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.completeKloosterman_weil (q : ℕ) [NeZero q] (a d : ℤ) :
  ‖completeKloosterman q (↑a) d‖ ≤ ↑q.divisors.card * √↑(q.gcd (a.natAbs.gcd d.natAbs)) * √↑q
MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.completeKloosterman_weil_zmod (q : ℕ) [NeZero q]
  (m : ZMod q) (d : ℤ) : ‖completeKloosterman q m d‖ ≤ ↑q.divisors.card * √↑(q.gcd (m.val.gcd d.natAbs)) * √↑q
'MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.completeKloosterman_weil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.completeKloosterman_weil_zmod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
	Command being timed: "timeout 120s lean -DElab.async=false -DwarningAsError=true WeilAudit.lean"
	User time (seconds): 8.26
	System time (seconds): 8.26
	Percent of CPU this job got: 95%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:17.21
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3661364
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 1521
	Minor (reclaiming a frame) page faults: 114726
	Voluntary context switches: 2361
	Involuntary context switches: 75
	Swaps: 0
	File system inputs: 605224
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
WEIL_AUDIT_PASS

```

Task 59bc547ed7184afd8cd31ff2eeb75e2c: {"task_id":"59bc547ed7184afd8cd31ff2eeb75e2c","state":"succeeded","cwd":"/workspace","timeout_seconds":15,"cpus":1,"memory_mib":512,"created":1796884900.9480703,"started":1796885039.779145,"ended":1796885039.8556724,"exit_code":0,"cancel":0,"truncated":0}
```
ReciprocalSignedZeroGcdLogBudget.lean: OK
ReciprocalSignedZeroGcdLogBudget.olean: OK
ReciprocalSignedZeroGcdLogBudget.ilean: OK
ZIP_BYTES 20355 SHA256 2737bdfc86dde3ee7380185ee88e15deec044bb1d95a732b951219c0b7292a57

```

Terminal delta: F043 S1 | ordinary reciprocal prefix and signed zero payment | actual modulus second moment | before signed-log and Weil audit pending | reuse checked finite signed/log suppliers and pinned cached Weil | after signed-log accepted +1 and existing Weil audit PASS | certified finite coverage 0 | sharp DFT/zero completion, Abel variation, second moment, owner assembly remain | S1/frozen root closures 0. Main skill read. No new external input, A/C/G19 changes or scope expansion.