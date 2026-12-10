# F043 — exact original zero-frequency replay accepted; narrow sharp coefficient replay

Baseline 318cccd4f71cdff04007545c3bae5bdc89f55b91. S1 b=3/4 hUpper, frozen F041/F043 and S2 unchanged. Original zeroLeft_prime_power_norm_le_gcd and completeKloosterman_zero_left_norm_le_gcd, unchanged original 62-line proof block from Part3CompletedReciprocalWeil.lean blob 43c2ce0883694f1c5230de154be551c4a8d64589 lines 267–328, verified in minimal environment importing only pinned LiLiuPrereqFouvryCompleteWeil. No new mathematical input. Isolated module only, not a second production provider.

Task 6b006e88b7ad43868eaeaef22f7c68fb: {"task_id":"6b006e88b7ad43868eaeaef22f7c68fb","state":"succeeded","cwd":"/workspace","timeout_seconds":145,"cpus":2,"memory_mib":6000,"created":1796886487.1921735,"started":1796886643.8013613,"ended":1796886702.0358253,"exit_code":0,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-narrow-zero-20261210.Pfj1kj
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-all16-pushforward-20261203-hIgFZD/full87_short_lib/MathlibNt/AnalyticNumberTheory/LargeSieve/LiLiuPrereqFouvryCompleteWeil.olean
/workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-all16-pushforward-20261203-hIgFZD/full87_short_lib/MathlibNt/AnalyticNumberTheory/LargeSieve/LiLiuPrereqFouvryCompleteWeil.olean: OK
PHASE_STRICT
'ImbalancedChen.Part3.completeKloosterman_zero_left_norm_le_gcd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
	Command being timed: "timeout 65s lean -DElab.async=false -DwarningAsError=true -o ReciprocalZeroFrequencyReplay.olean -i ReciprocalZeroFrequencyReplay.ilean ReciprocalZeroFrequencyReplay.lean"
	User time (seconds): 16.74
	System time (seconds): 31.13
	Percent of CPU this job got: 95%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:50.27
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3677892
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 3845
	Minor (reclaiming a frame) page faults: 129984
	Voluntary context switches: 9072
	Involuntary context switches: 157
	Swaps: 0
	File system inputs: 1195040
	File system outputs: 320
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
STRICT_PASS
39e0f1d3a86fbb80c93d73d8bc761c3f5d8991f4f050a50371f00e17c7aa0b7e  ReciprocalZeroFrequencyReplay.lean
14ceabee10e70184e94f9f3899471ebdf0c7e67ca638a37864af8820c32f5b6b  ReciprocalZeroFrequencyReplay.olean
f144f0cca24e58b6306be2ae80e97b831e28e508e4d2f42818ebe9a14f308b45  ReciprocalZeroFrequencyReplay.ilean
PHASE_KERNEL
	Command being timed: "timeout 60s leanchecker ReciprocalZeroFrequencyReplay"
	User time (seconds): 1.66
	System time (seconds): 5.23
	Percent of CPU this job got: 87%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:07.87
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3271356
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 5
	Minor (reclaiming a frame) page faults: 80550
	Voluntary context switches: 6406
	Involuntary context switches: 38
	Swaps: 0
	File system inputs: 55208
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
KERNEL_PASS

```
Strict exit 0 50.27s, independent kernel exit 0 7.87s, foundational axioms only. Source and object SHA256 checked again by archive task 817951474e98435c83737e260ecabd3d exit0. ZIP 51801 bytes SHA256 6db3b2aa91fcf11071eec26c4e2001888ce0bbb1cbf1493a5cd007b254bb6678, Base64 archive commit 4241e81cd0e751c667c5fce6e1a33bebe5161ca2 blob 739fe485cbb2e085ad0bd5a118703fa62647e7c1 exact content readback equality. Incremental archive (requires pinned Weil dependencies), not GitHub Release asset, no independent fresh restoration or separate reimport yet. Preserve /workspace/b-f043-narrow-zero-20261210.Pfj1kj. Do not double-count original mathematical result.

Next required nonzero coefficient supplier: original sum_sharpCoeff_norm_mul_divisorWeight_le and intervalResidues_eq_centered_add. Isolated source SharpFourierCoefficientReplay.lean contains exact proof blocks from pinned Part3CommonIntervalFourier.lean eedf4c993484b2907b05e92267330e2d66f0db29 lines 12–339 and 450–458, Part3TwoLongSmooth.lean e493103b213788a27b912b64701bc8e84c78fdb8 lines 22–23, P3BSharpTwoLongCompletion.lean 73b2b8716af6cb76568573d674966354acddbfc3 lines 21–153 and 169–201. Original private names used inside same isolated module; cyclicCharacter_eq_exp and longResidueMass relocated into that namespace, namespace closures retained. No new lemma statement or proof body added. Drop original unused two-long discrepancy and Poisson imports; use pinned Mathlib.Analysis.Fourier.ZMod, Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds, Mathlib.NumberTheory.Harmonic.Bounds, Mathlib.Algebra.Ring.GeomSum and Mathlib.Tactic. Prior historical harmonic log is empty and kernel log only says replaying, so do not count as independently verified source/object identity. Exact source provenance checked; isolated replay does not change production files or replace original provider.

Task 56425c62a6a942799128430e334f291f: {"task_id":"56425c62a6a942799128430e334f291f","state":"queued","cwd":"/workspace","timeout_seconds":180,"cpus":2,"memory_mib":7000,"created":1796886802.063148,"started":null,"ended":null,"exit_code":null,"cancel":0,"truncated":0}
```
(no output at checkpoint)
```
Strict100s, independent kernel60s, 2cpu7000MiB, total180s. Audit both target private declarations. No repeated full original import. After acceptance, adapt only actual prefix imports, preserve exact gcd and nonzero bounds; then Abel weighted sum and true second moment. No expansion to A/C/G19.

Terminal delta: F043/S1 hUpper | exact zero and nonzero Fourier coefficient supply | actual reciprocal prefix → modulus second moment | before zero-mode narrow replay pending, full import timed out twice | reuse original zero and sharp proof bodies, accepted signed-log/Abel and pinned Weil | after zero replay strict/kernel PASS, durable incremental archive, nonzero isolated replay submitted | new unique certified finite coverage 0 | nonzero, prefix, weighted sum, second moment, owner remain OPEN | S1 and frozen formula closures 0. No new math, no new external assumptions. Main skill read; previous reuse/audit and cost calibration retained.
