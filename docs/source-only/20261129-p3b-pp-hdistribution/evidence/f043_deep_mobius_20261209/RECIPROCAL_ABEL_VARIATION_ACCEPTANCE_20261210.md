# F043 — strict reciprocal Abel variation acceptance and object archive

Baseline 5de5a69fca2af68e4342ab85987aaebe697b3b75; S1 b=3/4; frozen F041/F043 and S2 unchanged. Actual theorem source 16fee8d92b4979b6b9332c89ba1c6dfd9d4b0264 blob 1c9f44f30d36b4c3ba461b3e773fbba8b4a4d25c. Reuse existing ReciprocalPairPhase.olean, pinned Mathlib exponential difference and telescoping. No new code, no repeated compilation. Final prior task now verified strict exit0 3.70s, independent leanchecker exit0 18.54s, reimport and foundational axioms PASS.

Task 5eb701e3906d4b9fa47ab49e60e571c1: {"task_id":"5eb701e3906d4b9fa47ab49e60e571c1","state":"succeeded","cwd":"/workspace","timeout_seconds":375,"cpus":2,"memory_mib":6000,"created":1796885438.3452902,"started":1796885736.3167486,"ended":1796885760.4438453,"exit_code":0,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-phase-variation-r3-20261210.sqdqTl
/workspace/b-f043-reciprocal-phase-r4-20261210.Asd7ac/ReciprocalPairPhase.olean: OK
PHASE_STRICT
'ImbalancedChen.Part3.reciprocal_phase_Ioc_variation_le' depends on axioms: [propext, Classical.choice, Quot.sound]
	Command being timed: "timeout 180s lean -DElab.async=false -DwarningAsError=true -o ReciprocalPhaseVariation.olean -i ReciprocalPhaseVariation.ilean ReciprocalPhaseVariation.lean"
	User time (seconds): 2.57
	System time (seconds): 0.92
	Percent of CPU this job got: 94%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:03.70
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3507136
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 741
	Minor (reclaiming a frame) page faults: 82796
	Voluntary context switches: 1074
	Involuntary context switches: 35
	Swaps: 0
	File system inputs: 134704
	File system outputs: 680
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
d441a9c9d94b769fc9158108c2e8655404caba98aaab4ec9cd1d9afab6018bc2  ReciprocalPhaseVariation.lean
3ee814ac37211f04e25c5885496e588f3dd034549ec12c1315248566f04583e6  ReciprocalPhaseVariation.olean
1fece1cbefc822625ad23e82e8112cf3575f335082b81038d28d1ae92de6a6ec  ReciprocalPhaseVariation.ilean
STRICT_PASS
PHASE_KERNEL
	Command being timed: "timeout 120s leanchecker ReciprocalPhaseVariation"
	User time (seconds): 3.88
	System time (seconds): 13.99
	Percent of CPU this job got: 96%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:18.54
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3116188
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 0
	Minor (reclaiming a frame) page faults: 68679
	Voluntary context switches: 5242
	Involuntary context switches: 95
	Swaps: 0
	File system inputs: 48304
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
ImbalancedChen.Part3.reciprocal_phase_Ioc_variation_le (L l u : ℕ) (C : ℤ) (hL : 0 < L) (hlu : l < u) :
  have f := fun q => Complex.exp (2 * ↑Real.pi * Complex.I * ↑C / (↑L * ↑q));
  ‖f u‖ + ∑ q ∈ Finset.Ioc l (u - 1), ‖f (q + 1) - f q‖ ≤ 1 + 2 * Real.pi * |↑C| / ↑L / ↑(l + 1)
'ImbalancedChen.Part3.reciprocal_phase_Ioc_variation_le' depends on axioms: [propext, Classical.choice, Quot.sound]
KERNEL_IMPORT_PASS

```

Archive task e9ccbb55744c442cbe600317ef071d88 succeeded exit0, all three source/object hashes checked against the receipt. ZIP 116921 bytes SHA256 409bf51b7f60dbc1c50a12fce2ab076290166e0df8a39df1b65d9edebe91b39d. Repository Base64 archive commit 52a229e4ad736ba636321cd8d712d0772ff78ce7 blob c152ef96f4d6c4487b67f02b77eb7191c9e933d3, exact 155896-character content readback equality. Not a GitHub Release asset (no release upload action available); independent clean restore not yet performed. Restore using base64 -d ReciprocalPhaseVariation.zip.b64 > ReciprocalPhaseVariation.zip, verify ZIP hash, extract to isolated compatible Lean path, use existing pinned ReciprocalPairPhase and Mathlib cache, and reimport. Preserve local /workspace/b-f043-phase-variation-r3-20261210.sqdqTl and /workspace/b-f043-reciprocal-phase-r4-20261210.Asd7ac. Archive is incremental, not full dependency closure.

Exact consumer: docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BSharpTwoLongMellin.lean blob a5a9e1ad4c6f9b9fea3f19b5c7a3fa865090c5b6, existing private weighted_Ioc_prefix_bound consumes intervalVariation and uniform prefix bound. The new verified statement is definitionally the same variation expression for the literal reciprocal phase. Do not write another Abel theorem. SharpReciprocalPrefixCandidate.lean blob 368b72e37e3ac2019d65555307d8b080f63de0d9 reuses private sharp Fourier and divisor weighted estimates from P3BSharpTwoLongCompletion.lean blob 73b2b8716af6cb76568573d674966354acddbfc3. Both original source-only subtree files are located, not automatically accepted. Targeted read-only cache probe 2a28e697a3384a86b8b9bf1a352b09cc: {"task_id":"2a28e697a3384a86b8b9bf1a352b09cc","state":"succeeded","cwd":"/workspace","timeout_seconds":25,"cpus":1,"memory_mib":512,"created":1796885908.6921403,"started":1796885921.4025486,"ended":1796885921.4511096,"exit_code":0,"cancel":0,"truncated":0}
```
TARGETED CACHE SEARCH
ROOT /workspace/b-f043-sharp-reciprocal-prefix-20261210.yMuUKV
ROOT /workspace/b-f043-sharp-reciprocal-prefix-20261210.yMuUKV
ROOT /workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-all16-pushforward-20261203-hIgFZD/full87_short_lib
DONE

```
No repeated heavy import, no full build. Prior cache-location task 925627efd1194ddfad27bfe35cee23d6 exit0 located exact accepted variation object and PairPhase object.

Prior PaperLib twisted-correlation regression independently rerun in local container this turn, actual output 68 13824 188112, exit0; no new unique coverage or Lean acceptance. Keep candidate external and isolated; no general rational-Weil dependency inserted.

Terminal delta: S1 hUpper/F043 | actual reciprocal phase Abel payment | actual modulus second moment | before variation verification and sharp prefix open | reuse existing PairPhase, pinned Mathlib, accepted signed log and ordinary Weil audit | after one necessary local declaration accepted and archived, sharp prefix and consumer still open | new certified finite coverage 0 | S1/frozen formula closures 0. Next recover compatible sharp Fourier and Mellin objects; reuse private suppliers only after exact source/object matching and acceptance; then literal sharp prefix and weighted estimate, actual second moment, owner assembly. No A/C/G19 edits or scope expansion.
