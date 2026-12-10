# F043 — accepted actual signed zero-frequency sum

Baseline 75c55326521a686a3a344cd55c5c1074647af30e. S1 hUpper b=3/4; frozen S2/F041/F043 unchanged. Prior log budget source bc17f5cd1d1f2458e6f93a2fe267962d735fd7b2 failed in import-only before proof elaboration, user44.72s/sys9.86s so not exclusively I/O. Do not repeat identical import; preserve candidate and accepted finite suppliers. Independent actual signed binding directly consumes reciprocal_actual_zero_gcd_sum_harmonic_le. New accepted declaration reciprocal_actual_signed_zero_gcd_sum_le, source 72e1cfa8dd1992c825a18ecf0eb30da22425577f blob 55da2be6215c1cc6588ddf0a28757f6d1d00874f. Actual k:Int nonzero, N,d>0, n,n' positive, a=n/g,b=n'/g, L=lcm(dn,dn'), C=Nk(b-a). Reuses pinned Init Int.natAbs_mul, Int.natAbs_natCast, Int.ofNat_sub, Int.natAbs_neg; prove exact abs C=N*abs k*(max a b-min a b) by ordering, then apply accepted finite harmonic bound with A=N*abs k. No generic additional theorem, no change of signs in actual sum; diagonal included only in nonnegative majorant. Result sum gcd(L,abs C)/L <= U*(tau(N*abs k)*H_U)^2. Actual zero-mode divisor bound now uses exact signed numerator, but no phase or complete sum bound claimed.

Task dd6791543cd741df9ede9e9a2fbcf39d: {"task_id":"dd6791543cd741df9ede9e9a2fbcf39d","state":"failed","cwd":"/workspace","timeout_seconds":170,"cpus":2,"memory_mib":6000,"created":1796882659.8325398,"started":1796882659.8392322,"ended":1796882714.9650443,"exit_code":124,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-zero-gcd-log-20261210.eiWFuQ
/workspace/b-f043-gcd-harmonic-finite-r3-20261210.j2OsZG/ReciprocalGcdHarmonicFinite.olean: OK
PHASE_IMPORT_ONLY
Command exited with non-zero status 124
	Command being timed: "timeout 55s lean -DElab.async=false -DwarningAsError=true ImportOnly.lean"
	User time (seconds): 44.72
	System time (seconds): 9.86
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:55.07
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 2217168
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 1358
	Minor (reclaiming a frame) page faults: 51749
	Voluntary context switches: 1491
	Involuntary context switches: 226
	Swaps: 0
	File system inputs: 799832
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 124

```

Task 05b19f0301d8477eb197861b10df0f33: {"task_id":"05b19f0301d8477eb197861b10df0f33","state":"succeeded","cwd":"/workspace","timeout_seconds":105,"cpus":2,"memory_mib":5000,"created":1796882847.3673952,"started":1796882870.6641364,"ended":1796882890.3114004,"exit_code":0,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-signed-zero-gcd-20261210.OPS0rT
/workspace/b-f043-gcd-harmonic-finite-r3-20261210.j2OsZG/ReciprocalGcdHarmonicFinite.olean: OK
PHASE_STRICT
'ImbalancedChen.Part3.reciprocal_actual_signed_zero_gcd_sum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
	Command being timed: "timeout 35s lean -DElab.async=false -DwarningAsError=true -o ReciprocalSignedZeroGcdSum.olean -i ReciprocalSignedZeroGcdSum.ilean ReciprocalSignedZeroGcdSum.lean"
	User time (seconds): 0.94
	System time (seconds): 0.47
	Percent of CPU this job got: 93%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:01.51
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1749668
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 335
	Minor (reclaiming a frame) page faults: 42602
	Voluntary context switches: 479
	Involuntary context switches: 17
	Swaps: 0
	File system inputs: 62920
	File system outputs: 160
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
141ba7a3db95c13cb75d342371c54f48a5b8222b406adff1af3e165b634ba11f  ReciprocalSignedZeroGcdSum.lean
d4e53882568bef8efbaac2d738dca647674174eab98f0580a7938570b17eb972  ReciprocalSignedZeroGcdSum.olean
8b0b6c5435611be89b2277c9ec608228d8770be0b5034a75d03b16f278dd2f15  ReciprocalSignedZeroGcdSum.ilean
STRICT_PASS
PHASE_KERNEL
	Command being timed: "timeout 40s leanchecker ReciprocalSignedZeroGcdSum"
	User time (seconds): 3.34
	System time (seconds): 13.42
	Percent of CPU this job got: 98%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:17.05
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1500356
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 1
	Minor (reclaiming a frame) page faults: 36528
	Voluntary context switches: 2840
	Involuntary context switches: 74
	Swaps: 0
	File system inputs: 22752
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
ImbalancedChen.Part3.reciprocal_actual_signed_zero_gcd_sum_le (d N U : ℕ) (k : ℤ) (hd : 0 < d) (hN : 0 < N)
  (hk : k ≠ 0) :
  (∑ n ∈ Finset.Icc 1 U,
      ∑ n' ∈ Finset.Icc 1 U,
        have g := n.gcd n';
        have a := n / g;
        have b := n' / g;
        have L := (d * n).lcm (d * n');
        have C := ↑N * k * (↑b - ↑a);
        ↑(L.gcd C.natAbs) / ↑L) ≤
    ↑U * (↑(N * k.natAbs).divisors.card * ∑ a ∈ Finset.Icc 1 U, 1 / ↑a) ^ 2
'ImbalancedChen.Part3.reciprocal_actual_signed_zero_gcd_sum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
KERNEL_IMPORT_PASS

```

Signed module strict1.51s, kernel17.05s, actual import passed, only propext/Classical.choice/Quot.sound. Packaging task 9551c50220f042499b45eb35c05755b9 exit0; ZIP27160 bytes SHA256 5d52d69b0642e9b9496cc86bd087902da8dfc52143265afc3754cb07478d24e7; repository Base64 fallback 6a0ff07eb15db9c33f24e31877f6326e5695ec22, blob e600a2fcae35e3298afb1981c7197ffc9942cf9c, exact 36217-character readback. Not Release; no independent clean restore. Depends on accepted finite harmonic and prior archives, pinned Mathlib. Preserve /workspace/b-f043-signed-zero-gcd-20261210.OPS0rT. Next indispensable action: obtain harmonic log supplier import recovery (or reuse an already accepted actual harmonic estimate, without rebuilding full project); then actual phase and sharp reciprocal prefix, Abel variation, second moment and actual owner consumer. No additional arithmetic detours. Terminal delta: S1 hUpper/F043 | actual zero completion budget | actual reciprocal prefix / modulus second moment | before signed binding and log open | after signed finite budget accepted and archived, log still import blocked | independent necessary declaration +1, archive +1, certified finite coverage 0, S1/frozen formula closures 0 | F041/F043 OPEN. No new external input, A/C/G19 edits, or proof scope expansion. Main skill read.