# F043 — remove the signed reindex from the necessary closure by phase duality

Baseline e76881fb8d21bd46454fb16f4719523bfa74af43; S1 b=3/4, frozen F041/F043/S2 unchanged. This is a source-level dependency reduction, not new Lean acceptance or an asymptotic result on other rows.

## Real consumer and cheaper exact route
Read P3BActualTaggedLowConductor.lean blob a67a11b236d2c2180f34a6f52ebe821e0dea728a, private ownerError_le_active_pool (used in P3BActualTaggedHighConductorAbove and P3BActualTaggedConductorBandRemainder). It already proves, for ANY F : Nat -> Complex, the norm of the actual owner sum with original signedSmall, high-cell complement, N^.21 and unit cuts is <= sum over original physical support with rho!=0 of norm(F q). Specialize F(q) = if D<q then highDiscrepancy 0 N d q else 0. Let Q be precisely that active support filtered by D<q. Original hCap gives q<=N^.6, support_squarefree gives positivity, support_coprime_target gives N.Coprime q. Original atom residue=N. Existing discrepancy_eq_nonprincipal_characters and conductor positivity (same proof as in P3BActualRawBand5978) give highDiscrepancy 0 = d.discrepancy on Q.

Crucial observation: the mathematical smoothing estimate in PHYSICAL_BOX_SMOOTHING_ALL_MODULI_ROW_PAYMENT_20261210.md and uniform box audit e76881f is uniform over ALL complex modulus weights of norm<=1, not only the original real signed rho. Each step uses the modulus weight only in a norm majorant; the old low-modulus twoLongJointSignedError theorem also accepts rho : Nat -> Complex with norm<=1. No assumption about the phase, support factorization or dependence on N, row, owner, or q. It is important to prove the uniform estimate with the quantifier over rho AFTER the eventual N threshold and same row/owner parameters, not an eventual estimate with a constant dependent on rho.

For fixed N, row and owner d, put E(q)=d.discrepancy q and define auxiliary test weight u(q)=0 if E(q)=0, otherwise conj(E(q))/norm(E(q)), with real norm cast to Complex. Then norm(u q)<=1 and u(q)E(q)=(norm(E(q)):Complex). Consequently norm(sum_{q in Q}u(q)E(q))=sum_{q in Q}norm(E(q)). Apply the already derived uniform smoothing bound to this u and Q, not to a replacement original rho. Its coefficient and intervals are independent of q except for the arbitrary modulus weight; the phase choice is fixed as a function of q before occurrence expansion, so every step remains valid. This is elementary duality on a finite sum, not a new analytic hypothesis, not a claim that the original rho equals the auxiliary phase, and not a positive variance estimate. Hence the exact existing ownerError_le_active_pool inequality gives the desired owner bound without needing an exact sign-preserving reindex theorem. Sum original ownerBank (<=13) and modeScalar (O(log² N)) with appropriate precision. Same method on literal previous raw paid slice if necessary; do not remove overlapping contributions twice. No change of hTail, masks, or production statements.

Decision: preserve OwnerPhysicalSignedReindexCandidate.lean blob c5993be29d73f694cbd031eb035d0d258fda664a for historical source only; it is no longer necessary for this sufficient route. Do NOT compile it again by default, do not mark it accepted, and do not create another signed reindex wrapper. The existing active-pool norm inequality is enough given the uniform smoothing supplier. Main missing analytic implementation remains that supplier on actual owner occurrence data. This is a real dependency reduction, not closure of F043.

## Actual role binding and occupancy
P5ActualRoughHeathBrownWords.lean (root path) blob 6ba7add390bbb457567ab4aba8b52f5bfc050324 defines roles j=replicate(j+1) mobius ++ replicate j one ++ [logarithm]. At order=0 both original groups are exactly [mobius,logarithm]. For locked row pair=([dyadic km,dyadic kn],[unit,dyadic kv]), i.val=0, the actual left remainder is [logarithm] on dyadic kn, right remainder [mobius,logarithm] on [unit,dyadic kv]. Row.leftFactors/rightFactors/selected/complement from 37fffe6/4768e62 are exact. P3BActualNormalizedOccurrenceCore.lean blob e308a6b8856e973239959a8b692abb80ae6a8bcc: normalizedOccurrenceFactor supported on Owns, norm<=1, dyadic_apply. Unit Mobius normalized factor is supported at 1, with literal value gamma=normalizedOccurrenceFactor z (s.y 1) .mobius .unit 1, |gamma|<=1. Keep gamma rather than require it equals one. Multiplication by this factor in ArithmeticFunction is scalar multiplication by gamma (divisor-antidiagonal, only divisor 1), and mellinTwist norm preserved, at 1 the phase is one. P3BActualMellinConvolution.lean blob d0d91f6dd7eab183d4fffc673776fa7d99673c6f: mellinTwist_mul, mellinTwist_apply, norm_mellinTwist_apply. Actual complementary coefficient is the two normalized log slots with respective Mellin phases, multiplied by gamma, gated by Owns C(nv). Actual short coefficient includes original selected real Mobius cutoff; selected_gate and roleCarrier retain it. P3BActualMediumKernel.discrepancy_eq_finiteProductKernel and attachMediumOwner_beta_eq_mixed_sum can bind directly. This is source derivation, no new elaborated lemma. Retain gamma even if zero; do not replace with unit value assumption. Both log slots use original roleCoefficient and roleProfile; original variation and rough cutoff suppliers remain necessary.

For actual occupied product scale use P3BActualSmoothCarrierWidening.lean, owned_complete_product_mem_widenedCarrier (lines 187–207), blockPairWeight_product_mem_physicalCarrier (lines 86–104), owned_group_products_le_of_occupied (lines 175–184). Taking actual integer assignments [M+1,X+1] and [1,Y+1] (M,X,Y positive dyadic lower endpoints) proves (M+1)(X+1)(Y+1)<=ceil(4096 exp(width) N). Thus MXY=O_width(N), uniformly in this occupied row, not inferred from the relaxed scale box which alone only yields N^1.003. Original owner strip and full Brun gap estimates may use this bound. No extra root assumption.

## Actual compiler receipt and stop decision
Environment probe task 15695e8029cb43f68e6d4ecb3d1bf0b7 succeeded, 818GiB disk free, 18522MiB available memory, lean 4.33.0-rc1 commit 62eed1db4d67327ec8120be05f1a1b0847d74561, version 0.03s. Prior workspaces and parent paths remain. Historical task IDs no longer found (retention), not evidence objects deleted. Attempted once on exact new signed-reindex candidate with changed resource snapshot and existing cache. Task 481648525f3c4b5ab8617feef47dee28 state {"task_id":"481648525f3c4b5ab8617feef47dee28","state":"failed","cwd":"/workspace","timeout_seconds":110,"cpus":4,"memory_mib":10000,"created":1796877074.6397886,"started":1796877074.647928,"ended":1796877174.009026,"exit_code":124,"cancel":0,"truncated":0}.
```
WORK=/workspace/b-f043-owner-signed-reindex-20261210.Jtoql2
f7029de3e6a9daaba0c044241fff4c53009a9d934b4df997dac8e237416514ad  OwnerPhysicalSignedReindexCandidate.lean
PHASE_DEPS
/opt/lean/lib/lean/Init.olean
/opt/lean/lib/lean/Init.olean
/workspace/b-f043-deep-mobius-20261209-r1/lib/ImbalancedChen/P3BActualTaggedHighConductorAbove.olean
/workspace/p2-migration-20261207/p0-replay-20261207/native-facets-20261207/official/batteries/.lake/build/lib/lean/Batteries/Tactic/OpenPrivate.olean
PHASE_STRICT
Command exited with non-zero status 124
	Command being timed: "timeout 90s lean -DElab.async=false -DwarningAsError=true -o OwnerPhysicalSignedReindexCandidate.olean -i OwnerPhysicalSignedReindexCandidate.ilean OwnerPhysicalSignedReindexCandidate.lean"
	User time (seconds): 3.88
	System time (seconds): 84.39
	Percent of CPU this job got: 88%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 1:39.20
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 1102556
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 10390
	Minor (reclaiming a frame) page faults: 47139
	Voluntary context switches: 61500
	Involuntary context switches: 53
	Swaps: 0
	File system inputs: 8377328
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 124

```
Strict build exit124 wall99.20s (timeout90s, teardown overhead), user3.88s system84.39s, RSS1102556KiB, major faults10390, file inputs8377328, swap0. No Lean error, no accepted object or independent kernel audit. Both direct dependencies resolved and source Git/SHA hashes matched. I/O-heavy failure persists despite light environment health; no exclusive cause established. Do not rerun; phase duality removes the candidate from the required cut anyway. No additional compile submitted.

Terminal delta: S1 hUpper | F043 locked row actual owner | original modeHighRemainderAbove via ownerError_le_active_pool | before extra unaccepted signed physical reindex plus actual smoothing implementation | after reindex not required, exact existing active pool + uniform phase choice suffices; actual normalized slot binding and smoothing implementation remain | new kernel acceptance 0, certified finite coverage 0, S1 and frozen F closures 0 | next implement actual uniform owner smoothing (including finite phase choice and source role binding) when cache usable, without new reindex wrappers. No external inputs, no changes A/C/G19, preserve S2 and all existing objects. Main skill read; referenced terminal-control support URI returned resource not found, so applied directly available main skill instructions.
