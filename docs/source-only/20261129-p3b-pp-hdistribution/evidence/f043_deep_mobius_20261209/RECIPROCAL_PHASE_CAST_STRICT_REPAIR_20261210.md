# F043 — actual phase cast and strict linter repair

Baseline f15a3131d1f04766b015a6efbf086cb417db1dcf, S1 hUpper b=3/4; frozen S2/F041/F043 unchanged. Existing phase candidate import succeeded 13.96s after the changed-budget diagnostic; no longer a demonstrated import blocker. First actual errors were HMul Int (ZMod L) at statement and change. Explicit cast of the same signed integer to ZMod L fixed both, commit b246e7596a2c1beb5092eb7808dc6ae1c3b3bc52 blob 87f8b7b499c023aa6068182a04b43c89cdf7864c. Next strict compile reported only unnecessarySeqFocus at field_simp <;> ring; proof axiom audit foundational, but exit1, not accepted. Replace with two sequential tactics, no disabling linter, no hypothesis or arithmetic change. Final candidate f6c703f181b0cbc2f329812b590de4433450a660 blob a33325201879128fd22d4629032835abc4dcb616. Exact same signed reciprocal phase using accepted integer and ZMod inputs; no new theorem candidates.

Task b55b8add5c264968b3a80534b1eef3c8: {"task_id":"b55b8add5c264968b3a80534b1eef3c8","state":"failed","cwd":"/workspace","timeout_seconds":435,"cpus":2,"memory_mib":6000,"created":1796883493.9803338,"started":1796883493.9872916,"ended":1796883510.7462442,"exit_code":1,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-reciprocal-phase-r2-20261210.b8V1l6
/workspace/b-f043-reciprocity-zmod-r2-20261210.J1pOuq/ReciprocalZModBinding.olean: OK
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Complex/CircleAddChar.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Tactic/FieldSimp.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Ring.olean
/workspace/b-f043-reciprocity-zmod-r2-20261210.J1pOuq/ReciprocalZModBinding.olean
PHASE_IMPORT_ONLY_LONG
ZMod.stdAddChar_coe {N : ℕ} [NeZero N] (j : ℤ) : ZMod.stdAddChar ↑j = Complex.exp (2 * ↑Real.pi * Complex.I * ↑j / ↑N)
Complex.exp_add (x y : ℂ) : Complex.exp (x + y) = Complex.exp x * Complex.exp y
	Command being timed: "timeout 180s lean -DElab.async=false -DwarningAsError=true ImportOnly.lean"
	User time (seconds): 10.36
	System time (seconds): 2.73
	Percent of CPU this job got: 93%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:13.96
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3468796
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 1288
	Minor (reclaiming a frame) page faults: 83184
	Voluntary context switches: 2275
	Involuntary context switches: 57
	Swaps: 0
	File system inputs: 465784
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 0
IMPORT_ONLY_PASS
PHASE_STRICT
ReciprocalPairPhase.lean:17:23: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  HMul ℤ (ZMod L) ?m.62

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
ReciprocalPairPhase.lean:40:23: error(lean.synthInstanceFailed): failed to synthesize instance of type class
  HMul ℤ (ZMod L) ?m.287

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
'ImbalancedChen.Part3.reciprocal_pair_common_denominator_phase' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
Command exited with non-zero status 1
	Command being timed: "timeout 60s lean -DElab.async=false -DwarningAsError=true -o ReciprocalPairPhase.olean -i ReciprocalPairPhase.ilean ReciprocalPairPhase.lean"
	User time (seconds): 1.95
	System time (seconds): 0.75
	Percent of CPU this job got: 99%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:02.71
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3485300
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 3
	Minor (reclaiming a frame) page faults: 82528
	Voluntary context switches: 244
	Involuntary context switches: 23
	Swaps: 0
	File system inputs: 720
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1

```

Task 486142884bc74b6fab56fc85ba20545e: {"task_id":"486142884bc74b6fab56fc85ba20545e","state":"failed","cwd":"/workspace","timeout_seconds":285,"cpus":2,"memory_mib":6000,"created":1796883564.4266868,"started":1796883564.4332104,"ended":1796883567.916353,"exit_code":1,"cancel":0,"truncated":0}
```
WORK=/workspace/b-f043-reciprocal-phase-r3-20261210.07p8p7
/workspace/b-f043-reciprocity-zmod-r2-20261210.J1pOuq/ReciprocalZModBinding.olean: OK
PHASE_STRICT
ReciprocalPairPhase.lean:38:29: error: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
'ImbalancedChen.Part3.reciprocal_pair_common_denominator_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Command exited with non-zero status 1
	Command being timed: "timeout 90s lean -DElab.async=false -DwarningAsError=true -o ReciprocalPairPhase.olean -i ReciprocalPairPhase.ilean ReciprocalPairPhase.lean"
	User time (seconds): 2.16
	System time (seconds): 1.21
	Percent of CPU this job got: 97%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:03.45
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 3485092
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 268
	Minor (reclaiming a frame) page faults: 92584
	Voluntary context switches: 541
	Involuntary context switches: 13
	Swaps: 0
	File system inputs: 58824
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1

```

Task 702c5a37c978498c966e1ddd6a3cd125: {"task_id":"702c5a37c978498c966e1ddd6a3cd125","state":"queued","cwd":"/workspace","timeout_seconds":285,"cpus":2,"memory_mib":6000,"created":1796883601.7961063,"started":null,"ended":null,"exit_code":null,"cancel":0,"truncated":0}
```
(no output yet)
```

Strict and independent kernel acceptance require final successful receipt. If final attempt fails, stop repeated edits and reassess exact root. Log budget separately accepted and archived this turn at f15a3131d1f04766b015a6efbf086cb417db1dcf. New independent local acceptances at least 1 (log), no new root closure or certified finite coverage; signed log instantiation, actual pair phase binding, sharp prefix, Abel variation, actual second moment and original owner consumer remain. No new external input, A/C/G19 edits, or scope expansion.