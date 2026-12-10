# F043 — accepted actual reciprocal pair phase
Baseline 7a9c3ce829232e8d1d37c2f498688b3d47bf5798. S1 hUpper b=3/4; frozen S2/F041/F043 unchanged. Prior common denominator phase accepted source f6c703f181b0cbc2f329812b590de4433450a660 blob a33325201879128fd22d4629032835abc4dcb616, strict3.35s kernel17.12s. Archive task 8e30b9fdf54c43528c5685864677221a exit0 ZIP79870 SHA256 a268dfb0c154f7854acc7e1fe6d804b5ba63cfed7f372c1802c34391e057a982, repository archive at baseline blob 9bde26f3ee25806187e4dafe31310672f8336dad length106497; observed readback exists. Do not double-count prior acceptance. New necessary declaration reciprocal_actual_pair_phase source 642034e86601415a04d10bd1298c7f3a5c0b5873 blob f3ff0f8a608a56188483be2dbd720242c705977c. Instantiates exact previous phase with B=dn,B'=dn',L=lcm(B,B'), g=gcd(n,n'),x=b=n'/g,y=a=n/g,A=Nk. q coprime L follows from existing B,B' coprimality and lcm_dvd_mul; nonzero L from original positive d,n,n'. Pinned Init lcm_mul_left, lcm_eq_mul_div, mul_div_assoc, coprime_dvd_right; Mathlib Nat.gcd_eq_gcd_ab yields t=q.gcdA L,j=-q.gcdB L. Both original denominator witnesses proved, no extra premises. First strict failure was haveI lint and Nat.cast_one; repair only those. 

Task 702c5a37c978498c966e1ddd6a3cd125: {"task_id":"702c5a37c978498c966e1ddd6a3cd125","state":"succeeded","cwd":"/workspace","timeout_seconds":285,"cpus":2,"memory_mib":6000,"created":1796883601.7961063,"started":1796883699.6399777,"ended":1796883722.0641155,"exit_code":0,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-reciprocal-phase-r4-20261210.Asd7ac
/workspace/b-f043-reciprocity-zmod-r2-20261210.J1pOuq/ReciprocalZModBinding.olean: OK
PHASE_STRICT
'ImbalancedChen.Part3.reciprocal_pair_common_denominator_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
	Command being timed: "timeout 90s lean -DElab.async=false -DwarningAsError=true -o ReciprocalPairPhase.olean -i ReciprocalPairPhase.ilean ReciprocalPairPhase.lean"
	User time (seconds): 2.29
	System time (seconds): 1.00
	Percent of CPU this job got: 98%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:03.35
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3503440
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 159
	Minor (reclaiming a frame) page faults: 87093
	Voluntary context switches: 414
	Involuntary context switches: 18
	Swaps: 0
	File system inputs: 34640
	File system outputs: 464
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
49f00ab40a64c7f009066b2d7157c4f777ef5e4fbfc70a7c91404fe8cf6c3615  ReciprocalPairPhase.lean
91c8e98892580b5f87dbf3bffa16b83c0b68b0000c9271361cb3abeb457c38c2  ReciprocalPairPhase.olean
ae24012e02ad8d202241860493afe3341c2c14783cd0b8c3de97c5b0553ac103  ReciprocalPairPhase.ilean
STRICT_PASS
PHASE_KERNEL
	Command being timed: "timeout 120s leanchecker ReciprocalPairPhase"
	User time (seconds): 3.68
	System time (seconds): 12.91
	Percent of CPU this job got: 96%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:17.12
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3112884
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 0
	Minor (reclaiming a frame) page faults: 69054
	Voluntary context switches: 4294
	Involuntary context switches: 83
	Swaps: 0
	File system inputs: 34552
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
ImbalancedChen.Part3.reciprocal_pair_common_denominator_phase (q L B B' : ℕ) [NeZero q] [NeZero L] (t j x y A : ℤ)
  (hqL : q.Coprime L) (hB : B.Coprime q) (hB' : B'.Coprime q) (ht : ↑q * t = 1 + ↑L * j) (hx : ↑B * x = ↑L)
  (hy : ↑B' * y = ↑L) :
  ZMod.stdAddChar (↑A * ((↑B)⁻¹ - (↑B')⁻¹)) =
    ZMod.stdAddChar (↑(-(A * (x - y))) * (↑q)⁻¹) * Complex.exp (2 * ↑Real.pi * Complex.I * ↑(A * (x - y)) / (↑L * ↑q))
'ImbalancedChen.Part3.reciprocal_pair_common_denominator_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
KERNEL_IMPORT_PASS

```

Task 34dbcfc7fa0d4d52850bf9ba0549b2b7: {"task_id":"34dbcfc7fa0d4d52850bf9ba0549b2b7","state":"failed","cwd":"/workspace","timeout_seconds":285,"cpus":2,"memory_mib":6000,"created":1796883912.1232796,"started":1796883921.690264,"ended":1796883925.894446,"exit_code":1,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-actual-pair-phase-20261210.4ZuwSb
/workspace/b-f043-reciprocal-phase-r4-20261210.Asd7ac/ReciprocalPairPhase.olean: OK
PHASE_STRICT
ReciprocalActualPairPhase.lean:27:2: error: Try this: 
  haveI̵

The goal is a proposition, so `have` is preferred over `haveI`.
The difference between `have` and `haveI` is that `haveI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
ReciprocalActualPairPhase.lean:45:15: error: unsolved goals
q d n n' N : ℕ
inst✝ : NeZero q
k : ℤ
hd : 0 < d
hn : 0 < n
hn' : 0 < n'
hB : (d * n).Coprime q
hB' : (d * n').Coprime q
g : ℕ := n.gcd n'
a : ℕ := n / g
b : ℕ := n' / g
L : ℕ := (d * n).lcm (d * n')
this : NeZero L
hqL : q.Coprime L
hleft : d * n * b = L
hright : d * n' * a = L
h : ↑1 = ↑q * q.gcdA L + ↑L * q.gcdB L
⊢ ↑1 + ↑L * -q.gcdB L = 1 + ↑L * -q.gcdB L
'ImbalancedChen.Part3.reciprocal_actual_pair_phase' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
Command exited with non-zero status 1
	Command being timed: "timeout 90s lean -DElab.async=false -DwarningAsError=true -o ReciprocalActualPairPhase.olean -i ReciprocalActualPairPhase.ilean ReciprocalActualPairPhase.lean"
	User time (seconds): 2.38
	System time (seconds): 1.60
	Percent of CPU this job got: 96%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:04.14
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3478120
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 305
	Minor (reclaiming a frame) page faults: 86806
	Voluntary context switches: 471
	Involuntary context switches: 27
	Swaps: 0
	File system inputs: 89320
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1

```

Task 39fcc6d0f2ce4556bc98af177e74fd02: {"task_id":"39fcc6d0f2ce4556bc98af177e74fd02","state":"succeeded","cwd":"/workspace","timeout_seconds":285,"cpus":2,"memory_mib":6000,"created":1796883960.9235318,"started":1796883960.930675,"ended":1796883983.1672595,"exit_code":0,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-actual-pair-phase-r2-20261210.lyrPAx
/workspace/b-f043-reciprocal-phase-r4-20261210.Asd7ac/ReciprocalPairPhase.olean: OK
PHASE_STRICT
'ImbalancedChen.Part3.reciprocal_actual_pair_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
	Command being timed: "timeout 90s lean -DElab.async=false -DwarningAsError=true -o ReciprocalActualPairPhase.olean -i ReciprocalActualPairPhase.ilean ReciprocalActualPairPhase.lean"
	User time (seconds): 1.99
	System time (seconds): 1.27
	Percent of CPU this job got: 100%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:03.27
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3493496
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 6
	Minor (reclaiming a frame) page faults: 88557
	Voluntary context switches: 139
	Involuntary context switches: 17
	Swaps: 0
	File system inputs: 2984
	File system outputs: 184
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
6036b842c9dc27a9fe06010f3e89f7fc4d47e9248ad6a6f4046d8a8642effd5d  ReciprocalActualPairPhase.lean
749f75a1eeefc3bfa3322d075ef5e33117e791c5d02dafd604ca6213fd249ef0  ReciprocalActualPairPhase.olean
6ac64f8b7a7013c6b479e3cbcee44f05652263749bda4daf983a503b4083afef  ReciprocalActualPairPhase.ilean
STRICT_PASS
PHASE_KERNEL
	Command being timed: "timeout 120s leanchecker ReciprocalActualPairPhase"
	User time (seconds): 3.60
	System time (seconds): 13.07
	Percent of CPU this job got: 98%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:16.98
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3111372
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 1
	Minor (reclaiming a frame) page faults: 68245
	Voluntary context switches: 2450
	Involuntary context switches: 98
	Swaps: 0
	File system inputs: 22800
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
ImbalancedChen.Part3.reciprocal_actual_pair_phase (q d n n' N : ℕ) [NeZero q] (k : ℤ) (hd : 0 < d) (hn : 0 < n)
  (hn' : 0 < n') (hB : (d * n).Coprime q) (hB' : (d * n').Coprime q) :
  have g := n.gcd n';
  have a := n / g;
  have b := n' / g;
  let L := (d * n).lcm (d * n');
  have C := ↑N * k * (↑b - ↑a);
  ZMod.stdAddChar (↑(↑N * k) * ((↑(d * n))⁻¹ - (↑(d * n'))⁻¹)) =
    ZMod.stdAddChar (↑(-C) * (↑q)⁻¹) * Complex.exp (2 * ↑Real.pi * Complex.I * ↑C / (↑L * ↑q))
'ImbalancedChen.Part3.reciprocal_actual_pair_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
KERNEL_IMPORT_PASS

```

Actual pair phase strict3.27s, independent kernel16.98s, reimport and axioms foundational only. Archive task e8ec2e45ab094211b18d90c9265b5d2a exit0 ZIP30071 SHA256 097419b9dec462c6332a9390c8d42f4a22a4135249b76badd87cf01ece6d3f0e, repository Base64 fallback 75de7f71c23cca1910f062d48fea064eb4b03b86 blob 3fdd9800afb842ea0040730a86aaac3247f9e1f5 exact 40097-char readback. Not Release; no independent clean restore for these new archives. Preserve /workspace/b-f043-actual-pair-phase-r2-20261210.lyrPAx and /workspace/b-f043-reciprocal-phase-r4-20261210.Asd7ac with prior integer/ZMod dependencies.
Terminal delta: S1 hUpper F043 actual occupied row | ordinary reciprocal prefix / modulus second moment | before actual phase instantiation, sharp prefix, variation, second moment pending | reuse accepted phase and pinned Bezout/lcm | actual phase instantiation independently accepted +1 and archive +1 | certified finite coverage 0 | signed-log instantiation, sharp prefix, variation and actual second moment/owner consumer still open | S1/frozen formula closures 0. Next indispensable action: compile existing SharpReciprocalPrefixCandidate, not another arithmetic wrapper. No new external input, no A/C/G19 edits, no scope expansion. Main skill read.