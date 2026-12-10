# F043 — stop repeated heavy imports; exact original zero-frequency narrow replay

Baseline ae0cca8a5285e6838257abb2486302f8e0e56e87. S1 b=3/4; frozen F041/F043/S2 unchanged. The literal sharp reciprocal prefix remains OPEN. Prior direct restored historical library attempt failed without a Lean proof diagnostic. No accepted object rebuilt, no new mathematical theorem, no PaperLib dependency inserted.

Task 740054c6707b4711b3b1fe5ffe9c9569: {"task_id":"740054c6707b4711b3b1fe5ffe9c9569","state":"failed","cwd":"/workspace","timeout_seconds":395,"cpus":2,"memory_mib":10000,"created":1796886197.2695954,"started":1796886226.2205887,"ended":1796886408.2968788,"exit_code":124,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-prefix-restored-20261210.Ovl9q7
SOURCE_BLOB 368b72e37e3ac2019d65555307d8b080f63de0d9
117b3b1abd919017d19feb3071d6c7ec1924aba48f978e3228e7fc6da83b7d5f  /workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-p1-joint-return-20261204-w4wQu6/lib/ImbalancedChen/P3BSharpTwoLongCompletion.olean
3b058fa19726f943c855ca56881a6b66694bff7a29b7fbd5c7342293a9edceca  /workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-p1-joint-return-20261204-w4wQu6/lib/ImbalancedChen/P3BSharpTwoLongMellin.olean
9db07ca2dbf23c81dacdc6cd9de8952453ef3ec85d9f7bbf6ca2ebf9bc17d786  /workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-p1-joint-return-20261204-w4wQu6/lib/ImbalancedChen/Part3CommonIntervalFourier.olean
8949296f9c07817342b588e151dea76452d11989a3d3df58be137ba17ecd0fba  /workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-p1-joint-return-20261204-w4wQu6/lib/ImbalancedChen/Part3TwoLongSmooth.olean
ac3e78f3a3eed2fb89e5357e5663b8366be38911a1eed06c8dc51a79fea00fa0  /workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-p1-joint-return-20261204-w4wQu6/lib/ImbalancedChen/Part3CompletedReciprocalWeil.olean
HISTORICAL_SOURCE_LOCATOR
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/p2-migration-20261207/restored/fs/workspace/line-b-f043-p1-joint-return-20261204-w4wQu6/lib/ImbalancedChen/P3BSharpTwoLongCompletion.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/batteries/.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.olean
PHASE_STRICT
Command exited with non-zero status 124
	Command being timed: "timeout 180s lean -DElab.async=false -DwarningAsError=true -o SharpReciprocalPrefixCandidate.olean -i SharpReciprocalPrefixCandidate.ilean SharpReciprocalPrefixCandidate.lean"
	User time (seconds): 3.22
	System time (seconds): 175.53
	Percent of CPU this job got: 98%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 3:01.97
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1321472
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 3147
	Minor (reclaiming a frame) page faults: 48955
	Voluntary context switches: 5147
	Involuntary context switches: 87
	Swaps: 0
	File system inputs: 2094856
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 124

```
181.97s elapsed, system 175.53s, user 3.22s, RSS 1321472 KiB; strongly system-time/file-read dominated but no specific import causally isolated and no OOM evidence. Prior import-only timeout 180.52s on different historical overlay. Stop repeated full import and do not increase resources blindly.

## Exact original zero-mode replay
Original ImbalancedChen/Part3CompletedReciprocalWeil.lean blob 43c2ce0883694f1c5230de154be551c4a8d64589 lines 267–328: private zeroLeft_prime_power_norm_le_gcd and public completeKloosterman_zero_left_norm_le_gcd. Copy this exact 62-line block without proof or statement change into a temporary module ReciprocalZeroFrequencyReplay.lean with sole import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompleteWeil, namespace ImbalancedChen.Part3, noncomputable section, open Finset MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry, open scoped BigOperators; close section/namespace and #print axioms ImbalancedChen.Part3.completeKloosterman_zero_left_norm_le_gcd. Existing original complete Weil module cached import/axiom audit PASS, object SHA256 8db380a13852ab07f636aa426bfa464265d7d611fc7d60110bb11114759f787b. Exact selected object checked in submitted command. This is an isolated import-minimization replay, not a parallel production API, and cannot be imported together with the original module under the same public declaration name. Do not count replay as newly proved mathematics or merge duplicate declarations.

The original proof uses prime-power descent and coprime CRT, not the ArithmeticPoisson supplier. The target is norm(completeKloosterman q 0 a) <= gcd(q,abs a). Ordinary Weil alone gives a weaker zero-frequency budget. This exact target is necessary in the current prefix's hZ, and later consumes the already accepted signed-zero logarithmic estimate. No modified arithmetic bound or new assumption.

Task 6b006e88b7ad43868eaeaef22f7c68fb: {"task_id":"6b006e88b7ad43868eaeaef22f7c68fb","state":"queued","cwd":"/workspace","timeout_seconds":145,"cpus":2,"memory_mib":6000,"created":1796886487.1921735,"started":null,"ended":null,"exit_code":null,"cancel":0,"truncated":0}
```
(no output at checkpoint)
```
Single strict command: timeout 65s lean -DElab.async=false -DwarningAsError=true -o ReciprocalZeroFrequencyReplay.olean -i ReciprocalZeroFrequencyReplay.ilean ReciprocalZeroFrequencyReplay.lean; independent leanchecker timeout60s only if strict succeeds. 2cpu6000MiB, total145s. No acceptance until actual result. This isolates whether the existing finite proof needs the heavier Poisson dependency, without rebuilding the original module or changing project source.

Other exact remaining source providers: original Part3CommonIntervalFourier.lean blob eedf4c993484b2907b05e92267330e2d66f0db29 imports all Mathlib. Historical narrow predecessors Part3ActualIntervalGeometricSum.lean feafdd0af9f104802afee9e6dcec0de73cbdfca9; Part3IntervalFourierChordLower.lean 67d6f1f51ee26312ae5e773775813874b96477dd; Part3IntervalHarmonicPairBound.lean 4b98ffca94b7ba4715d6f54176ebab1d2fe4f0b1. The latter has historical first and kernel logs. Before extracting any other code, verify these receipts/object identity, and prefer the exact accepted provider. Do not spawn further helper proofs or generic interfaces. If the narrow zero replay fails, inspect first concrete diagnostic; if import fails again, investigate compatible existing cache/runtime rather than retrying blindly.

Terminal delta: S1 hUpper/F043 | literal reciprocal prefix zero mode | actual modulus second moment | before two heavy attempts timeout, prefix OPEN | reuse original zero proof and audited complete Weil object; accepted Abel variation and signed-log retained | after actual timeout diagnosis, one isolated narrow replay submitted; status above | new verified declarations 0 unless final evidence, certified finite coverage 0 | nonzero DFT/harmonic, zero replay, actual prefix, weighted sum, second moment and owner remain | S1/frozen formula closures 0 | next retrieve narrow replay receipt and audit actual sharp DFT provider. No A/C/G19 changes, no new external input. Main/reuse/fast-feedback skill texts read; supporting reference paths unavailable in prior rounds.
