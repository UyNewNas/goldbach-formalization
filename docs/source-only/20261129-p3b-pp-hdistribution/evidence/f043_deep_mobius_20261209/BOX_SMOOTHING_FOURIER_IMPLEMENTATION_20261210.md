# F043 — first necessary box-smoothing Fourier implementation

Baseline d53b732cff7766c01edb0d45532c70fcffaa9c38. S1 b=3/4, frozen S2/F041/F043 unchanged. Source-only implementation, not Lean acceptance. Actual locked row (.12,.32,.56) with uniform box e76881f. No extra row, new external theorem or generic reindex.

## Reuse
P3BSharpTwoLongCompletion.lean (source-only subtree) already has private sharpCoeff_eq_sum, norm_sharpCoeff_le, intervalResidues_eq_centered_add and divisor harmonic completion, using Part3CommonIntervalFourier.lean (root path) namespace ActualIntervalGeometricSumSourceOnly.phaseAt and IntervalFourierChordLowerSourceOnly.normalized_interval_fourier_coeff_bound. The latter proves the exact normalized min(length/q,1/(2 min(r,q-r))) for Ico intervals, including empty intervals. No need duplicate geometric series/chord/sine/harmonic proofs. P3BSharpTwoLongBrun.lean blob 413322ea8ac6bae591bf39c54bf70824bf5355ce twoLongQuotientCarrier_Ioc preserves original right-closed quotient endpoints. P3BSharpTwoLongMellin.lean blob a5a9e1ad4c6f9b9fea3f19b5c7a3fa865090c5b6 weighted_Ioc_prefix_bound and norm_twoLongProductError_Ioc_weighted_le retain literal prefixes and variation. Part3CompletedReciprocalWeil.lean blob 43c2ce0883694f1c5230de154be551c4a8d64589 norm_completeKloosterman_le_divisor_weight and completeKloosterman_zero_left_norm_le_gcd retained for modulus reciprocity.

## One exact implementation
BoxSmoothedIntervalFourierCandidate.lean source commit ed72991f27905b7727404e73a4c6b1e1448a6443, static correction d8eb7d7c4eb464607817ef0014e231a105e59ba8, blob 197763667aa62147796f6384c564e2b09f47a099. Declaration ImbalancedChen.Part3.norm_boxSmoothedIntervalCoeff_le. For q>=2, 1<=r<q, lo<=hi and H>0, bounds the literal normalized coefficient (q H)^(-1) sum_{lo<=n<hi} sum_{0<=h<H} phaseAt(r/q)(n+h) by min((hi-lo)/q,1/(2t))*min(1,q/(2tH)), t=min(r,q-r). Prove exponential phase addition and finite product, then apply the original normalized coefficient supplier TWICE, second interval Ico 0 H, rescale q/H, multiply. Exact original Ioc endpoints lo=L+1, hi=U+1; r positive representative of the required cyclic sign, including negative frequencies by r=q-|k|. Empty reversed interval handled by original empty case in consumer, no new analytic assumption. Finite double sum equals Fourier coefficient of the periodized box average by direct counting; original residue inversion still to bind in Lean. Candidate has not been elaborated. Static source readback contains no forbidden proof tokens; not an axiom audit. No compile queued for this candidate due to below import blockage. No numerical certificate needed, no synthetic coverage claimed.

## Finite phase choice diagnostic
Used smaller equivalent formula u(q)=(norm(E q):Complex)/E q, with zero handled by Lean totalized division, rather than explicit conjugation. It gives norm(u)<=1 and uE=norm(E) by norm_div and div_mul_cancel₀. Scratch OwnerPhaseChoice.lean defines ownerPool_sum_norm_le_of_uniform_phase, assumes uniform bound for all norm<=1 test weights on same Q, concludes sum norm(E q)<=B. This is just the required finite duality step from d53b732; do not interpret h as a new external input or the uniform smoothing bound as proved. Only direct imports Mathlib.Analysis.Complex.Basic and Mathlib.Analysis.Normed.Group.BigOperators, no original heavy root import. Task 919ffcbfd8254664a1fae34f442a9c24, state {"task_id":"919ffcbfd8254664a1fae34f442a9c24","state":"failed","cwd":"/workspace","timeout_seconds":55,"cpus":2,"memory_mib":5000,"created":1796877384.6017559,"started":1796877466.9599998,"ended":1796877508.6136453,"exit_code":124,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-phase-choice-20261210.6iLyET
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Complex/Basic.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Normed/Group/BigOperators.olean
PHASE_STRICT
Command exited with non-zero status 124
	Command being timed: "timeout 40s lean -DElab.async=false -DwarningAsError=true -o OwnerPhaseChoice.olean -i OwnerPhaseChoice.ilean OwnerPhaseChoice.lean"
	User time (seconds): 2.10
	System time (seconds): 37.63
	Percent of CPU this job got: 98%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:40.14
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 699416
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 1116
	Minor (reclaiming a frame) page faults: 25129
	Voluntary context switches: 1124
	Involuntary context switches: 22
	Swaps: 0
	File system inputs: 310296
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 124

```
Exit124, wall40.14s, user2.10s, system37.63s, RSS699416KiB, 1116 major faults, no Lean proof diagnostic. Direct dependencies resolved; no accepted object. Even minimal imports still fail under this worker's read conditions. Stop repeated submissions. This does not prove the scratch source has no errors. Source scratch retained at /workspace/b-f043-phase-choice-20261210.6iLyET/OwnerPhaseChoice.lean; can inline the phase argument at actual consumer instead of requiring a standalone theorem. No fresh source root/hTail changes. Main skill read, supporting references previously inaccessible.

Terminal delta: S1 hUpper | F043 locked owner smoothing | original ownerError_le_active_pool and actual normalized occurrence expansion | before uniform smoothing coefficient not implemented | reused original normalized_interval_fourier_coeff_bound twice, original exact quotient/Abel/Weil suppliers | after one necessary attenuation source candidate implemented, phase minimal import failed | new kernel accepted declarations 0, certified finite coverage 0, S1/frozen F closures 0 | F041/F043 OPEN. Next: actual box-average discrepancy identity, physical boundary/mean and modulus reciprocity implementation; verify candidate with compatible healthy cache before production import. Do not repeat accepted interval/geometric proofs or stopped signed reindex. No extra compiler tasks, no new external inputs, no changes to A/C/G19.