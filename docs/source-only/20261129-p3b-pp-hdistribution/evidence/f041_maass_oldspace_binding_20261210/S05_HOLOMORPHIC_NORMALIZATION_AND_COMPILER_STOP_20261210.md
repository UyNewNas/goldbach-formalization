# F041 S05 exact holomorphic normalization and S03/S04 integration stop
Baseline 66c7c4c2e3923c648b32294507f850b105b3f7a9. S1 b=3/4, frozen F041/F043 and S2 unchanged. No new external theorem or proof wrapper.

## Actual source binding
- Part3NativeHolomorphicFourierNormalization.lean blob c75f3be3c7b83c68c406aa022ed79272b00806c8 lines 29–44,90–95: holomorphicScale r n=(4*pi*n)^r, holomorphicRho=qExpansion/scale, holomorphicR=sqrt(n)*rho. The original DI row is frameR with the actual normalized frame.
- Part3OriginalHolomorphicCuspFrames.lean blob 6a02dc6dfd291b98d89ad82bf60fdbf0b0a189ec lines 75–91,117–137: frameR and sieveCoeff=n^(-(2r-1)/2)*qExpansion; existing sieveCoeff_eq_scaled_R proves sieveCoeff=(4*pi)^r*frameR for positive n at either actual cusp.
- Part3ActualHolomorphicPacketMeasure.lean blob 61e87ad47a5bee5bafbca628df41197dbe5d392c lines 30–40: holomorphicWeight=2j+2, holomorphicRow=sqrt((2j+1)!/(4*pi)^(2j+1))*sieveCoeff on the actual complete formsBasis and originalFrame one. Set r=j+1, k=2r. Exact printed row R_H=sqrt(4*pi*Gamma(k))*frameR. For fixed basis form the factor is independent of n, so the squared sum over n is exactly 4*pi*Gamma(k) times DI squared sum. Relative to Drappeau 4.23 (Gamma(k) already present), only uniform 4*pi cost. No k-dependent additional loss, no new classical theorem.
- Part3ActualHolomorphicTrace.lean blob e9eb2b0eb85b13a96ed699062cae1bb79300ee77 lines 23–62: existing holomorphic_trace_scale_sq and the original holomorphicRow-to-frameR identity establish these same factors. Reuse these proofs; no duplicate normalization lemma needed. S05 exact source normalization audit now complete at source level; actual classical applicability and original raw hypotheses remain explicit, not formally discharged. Prior S05 audit 66c7c4c2e3923c648b32294507f850b105b3f7a9 preserved.

## S04 actual diagnostic, stop
Task f1adfb5af40a4488baf111b89640ca4b: {"task_id":"f1adfb5af40a4488baf111b89640ca4b","state":"failed","cwd":"/workspace","timeout_seconds":75,"cpus":4,"memory_mib":10000,"created":1796874984.8014905,"started":1796875591.2660756,"ended":1796875653.573262,"exit_code":124,"cancel":0,"truncated":0}. Queue delay 606.46s. Work /workspace/b-f041-same-family-exceptional-binding-min-20261210.0XXLWU. Both direct deps resolved. Exit124; wall61.28s, user2.35s, system53.50s, RSS322368 KiB, major faults374, file inputs267848, no swap. No Lean error output, no accepted object. Low RSS and system time suggest import/read bottleneck, not proof of exclusive cause; not an OOM diagnosis. Exact output:
```
WORK=/workspace/b-f041-same-family-exceptional-binding-min-20261210.0XXLWU
DIRECT_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/b-f041-exceptional-oldspace-r2-20261210.MWlgOm/ActualExceptionalOldspaceApplicationCandidate.olean
/workspace/b-f041-same-family-root-20261209-r2/lib/ImbalancedChen/Part3ActualQuotientMaassPeriod.olean
PHASE_EXCEPTIONAL_BINDING_MIN
Command exited with non-zero status 124
	Command being timed: "timeout 60s lean -DElab.async=false -DwarningAsError=true ExceptionalBindingMin.lean"
	User time (seconds): 2.35
	System time (seconds): 53.50
	Percent of CPU this job got: 91%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 1:01.28
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 322368
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 374
	Minor (reclaiming a frame) page faults: 11006
	Voluntary context switches: 2748
	Involuntary context switches: 10
	Swaps: 0
	File system inputs: 267848
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 124

```
S03 corrected minimal task e64a23e61aaf41fa9cad46872805acd8 previously timeout; alternate worker HTTP404. Stop both repeated integration checks pending changed cache/worker evidence. No new compiler task. Existing independently accepted S03/S04 conditional aggregation objects and source repair 9f8c406b6af7f0068ee8191ff3927db80af7ac81 preserved. Root candidate unaccepted. No changes to A/C/G19.

Terminal delta: S1 hUpper/F041 | S05 holomorphic raw normalization | Part3ActualRegularSieveApplication | before source definition confirmation missing; after exact native q-expansion -> DI -> printed row verified and existing proof reuse identified | new accepted declarations 0, finite coverage 0, S1/frozen formula closures 0 | root OPEN. Next indispensable action is restore compatible healthy worker or reuse recovered cache and validate actual S03/S04 root applications; no more generic wrappers or redundant source audit. F043 unchanged. Skill read.
