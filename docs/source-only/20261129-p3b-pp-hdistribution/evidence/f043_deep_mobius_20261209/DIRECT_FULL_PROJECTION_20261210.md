# F043 — direct full-beta projection, bypassing the deep restoration detour

Baseline fdcd71d8ed5ae24dd9bcb9642e86824a30761c98. Active S1 b=3/4, frozen F041/F043 and S2 unchanged. Mathematical reduction using already accepted suppliers, not compiled Lean, not a new asymptotic bound for the remaining signed full discrepancy. No new hypothesis in the original target. This replaces the *required proof route*, not any original formula or accepted source. Preserve all old certificates and candidates.

## 1. Exact consumer and existing supplies

Let P=17, R=floor(sqrt(N)/log(N)^(P+2097160)), D=floor(N^(191/384)), Q=floor(N^(3/5)), C=max(R,D). The previously accepted log-half consumer `checked_original_upper_from_logHalf_tail` (evidence/f043_conductor_loghalf_20261208/UpperConductorLogHalfApplicationCheck.lean) already takes modeHighRemainderAbove R D at accuracy P, with old wideBrun/oneBrun exclusions. The later wide-one-Brun refinement may be retained if desired, using its actual prior consumer and same row predicate; do not silently change the exclusions. The following estimate holds for ALL actual rows and so does not itself require any Brun predicate.

Reuse:
- P3BActualFarLowBetaLowProjection.eventually_owner_lowBeta_lowProjection_logAccuracy: for the exact R above, uniform in every actual owner and EVERY real Tbeta after the constant and eventual N have been chosen.
- P3BActualTaggedConductorBandRemainder.modeHighRemainderAbove_sub_conductor_le_pool: finite comparison of arbitrary conductor cutoffs on the same physical cutoff, with the original active-modulus cap.
- P3BActualTaggedConductorSplit.discrepancy_eq_nonprincipal_characters (private), and existing highDiscrepancy/lowDiscrepancy definitions; positive conductor divides the positive modulus.
- P3BActualMediumAtomSum.Row.ownerBank_card, modeScalar_norm_le_log_sq, low_mode_budget_cancel.

## 2. Restore the full beta at the level of the already paid projection

For each actual owner atom d define a finite threshold T_d = sum_{m in d.betaCarrier} |d.beta(m)|. For every m in the carrier, |d.beta(m)|<=T_d by nonnegativity and single_le_sum. Consequently lowBeta d T_d m = d.beta m ON THE CARRIER. It is not necessary or generally true that the two atom structures are equal outside the carrier. alpha, both carriers, q, N and residue unchanged.

Unfold bdhAmplitude: the original beta amplitude and the lowBetaAtom beta amplitude at T_d agree termwise for every q and chi. The lowDiscrepancy projections therefore agree for every q. Instantiate the already accepted uniform threshold theorem with T_d, which is allowed to depend on N, row and owner. Its constant does not depend on this threshold. Obtain exactly
    sum_{q=1}^Q |lowDiscrepancy R N d q| <= K0*N/log(N)^(P+2).
No high-beta bound, moving near restriction, small/middle centered divisors, or new truncation proof is needed to pay this full projection. The previous lowBetaAtom theorem was proved using the original divisor-power majorant, not a bound by T_d.

## 3. One physical cutoff and one full character projection

Write H_R(q)=highDiscrepancy R N d q, L_R(q)=lowDiscrepancy R N d q. On q>0 the conductor is positive and divides q. Since the principal character is excluded in both definitions,
    H_0(q)-H_R(q)=L_R(q)  (all q>0);
    H_R(q)=0 for q<=R.
These are direct finite character filter identities. H_0 equals the entire nonprincipal projection; for N coprime q, this is the original d.discrepancy q by discrepancy_eq_nonprincipal_characters, and for noncoprime N every character factor at N vanishes. Thus the use of H_0 DOES NOT introduce a principal term or change the mean. For q=1 the nonprincipal sum is empty. Only positive q contribute to the actual owner-pool comparison. Physical truncation identity on the actual positive product a*q:
    if D < a*q then H_R(a*q) else 0
      = if max(D,R) < a*q then H_R(a*q) else 0.
For a*q=0 both physical cuts are false, so no conductor bound at modulus zero is needed.

Let A = modeHighRemainderAbove 0 C, and H = modeHighRemainderAbove R D, with exactly the same actual original arguments. The preceding pointwise identity gives H=modeHighRemainderAbove R C. Apply the existing modeHighRemainderAbove_sub_conductor_le_pool to cutoffs 0,R at common C. By section 2 its right side is bounded by
    |modeScalar| * sum_owner sum_{q=1}^Q |L_R(q)|
      <= 36*13*K0*N/log(N)^P.
The proof uses the same cap, positive support and original rho. Constants are fixed before N, row and owner; cutoffs C may move with N since the finite comparison is uniform. Hence
    |A-H| <= 468*K0*N/log(N)^17.
Both directions follow by triangle inequality, so the original log-half hTail and a bound for A on exactly the same row scope are equivalent modulo a change of uniform constant. Eventually R>D since 1/2-191/384=1/384>0 and log powers are fixed. Retaining C=max(R,D) removes the need to prove that comparison in the adapter.

This is a direct mathematical bridge to the actual existing log-half consumer. Earlier below-conductor/deep-physical, near/high-beta restoration and local Brun candidates are not necessary prerequisites for this bridge. It does not invalidate their accepted lemmas or prove the remaining A estimate. If the later wider Brun consumer is used, use its exact already checked prefix; the same uniform comparison pays the change on that smaller family, but verify the actual terminal composition rather than assuming an existing log-half wrapper has the wider exclusions.

## 4. F041 applicability: hard limitation, not an alternative proof

Rechecked P3BM001ActualMediumClassicalSpectralReturn, P3BActualTaggedRegularMedium and P3BActualTaggedRegularSum at baseline. The present F041 RestrictedMediumTarget still requires MediumAdmissible and UniformAuxiliarySW; the actual physical-cell consumer requires physicalRegularBox AND LegalPartition. A is the original complement of precisely that eligible cell set. Existing accepted fallback audit and actual_full87_outside_medium give a strict physical exponent obstruction: 153/256 < .5977; a global change of tensor grouping cannot pay the original high fallback by those same NumericGates. This is already established, not new work. The original rho, hMajor, hDensity, hCap, historical tests and classical eight fields remain untouched. No new blanket spectral assumption, no substituted policy, no proof that the actual A is large.

## 5. Minimal formal implementation, once compiler works

One necessary direct comparison module, not a new analytic framework:
1. On-carrier amplitude identity at T_d; derive full owner projection by the existing uniform theorem.
2. Finite high0-minus-highR identity and vanishing for q<=R; exact replacement of D by max(D,R).
3. Existing mode pool comparison, owner count, scalar and logarithmic payment.
4. Consume in the existing exact log-half upper application, keeping width/delta selection and all other assumptions.

No need to replay full deep candidates, F031/G19, Full87 or numerical tables. This is shorter than finishing the current physical restoration candidate and below-conductor bridge independently. No new Lean file written this turn: compiler still unavailable, and repeated unaccepted candidates should not proliferate. P1 session terminated; Slava, P2, P3 returned SSE HTTP 429. Main and theorem-reuse skills read; previously inaccessible reference attachments remain a limitation.

Terminal delta: one new mathematical direct comparison route; new accepted Lean declarations 0; newly proved full signed A estimate 0; new certified numerical coverage 0; F closure 0; S1 closure 0. The outstanding genuine analytical estimate is |modeHighRemainderAbove 0 C|=O(N/log^17 N), with the actual signed coefficient and original row exclusions. Same-family original classical applicability and matching density also OPEN. Stop optional wrapper work unless it reduces this exact required proof or can be compiled. No claim of final theorem proof.
