# Round 44 — actual residual geometry and fixed-piece kernel oscillation

Original V4 F076.mass.domain, F076.1/F076.2 scope; manuscript b09e5791235ea2249ebc100db9d728251b276efa. Re-read the uploaded V4 blueprint nodes and Feedback.md; only predetermined fixed finite affine pieces or proved limit-measure continuity sets, no arbitrary measurable domains. Common Q, variable residual with common positive lower bound; repeated labels not merged.

New ImbalancedChen/F076V4DomainKernel.lean commit b54c2e87fed6471d117399382a119db2277e2939; initial task a51e5c2d32e54b03a5e265c2414adb59 failed ambiguous residual namespace and unreachable ring, repaired commit 78c3b234ad23e551d47dd8373bc8d420eb5b9945. Strict task c01efc6bf63a485ca61fc68ad4c598e3 exit 0. Source SHA256 1fd4e4b0c4c7ae8f3a514b180bea39ccebf168ee6b2dd343be4800b9ae8a9f1f, object dbf7e99547a7fef891c3355ea96789e37332afd97d8ac7108e480697dc8e6c20. All four printed axioms standard. residual_coordinates proves actual L(B)=lambda-sum(log p/log N) on the finite distinct prime set. residual_oscillation bounds absolute residual difference by rank*h. kernel_oscillation proves |sigma/L-sigma/M| <= S*d/ell^2 for common positive lower bound ell, fixed nonnegative coefficient sigma<=S and residual distance <=d. box_kernel_oscillation combines to S*k*h/ell^2. This handles within-box kernel error on the same coefficient piece; varying branch coefficients must be separated by original true affine walls, identically zero walls retain original equality rule. It does not yet construct the full cover or establish continuous integral equality. Next build fixed mesh sign classification and lower/upper coefficient envelopes for actual original labelled tuples; no more generic normalization algebra.

R43 receipt verified present; normalized_theta_limit independently reconfirmed task 5e266a77947a4419aa3648d9832b6964 exit 0. Its domain convergence premise remains OPEN. No F076 promotion.

Historical collision closure: task a09b887992a44dc2a6780d117b8fab21 stopped at additional unreachableTactic historical lint in FiniteSieveEuler; task 7c74f4f266324c13b594f703ed71b189 compiled unchanged FiniteSieveEuler with scoped unnecessarySeqFocus/unusedTactic/unreachableTactic exceptions, source d1eb27002ef3da1327a4574067241a26fd825a6e50c1cd9b530b4ace21db42f7 / object fb78d1df52ad80cb5c68d067360ddf2b13998ae4ede99f5084641011e5f95d43, stopped at CenterPrimeTail historical unnecessarySeqFocus. Retry 7a68a0ca1dcd4fcaa1f262f087903ae8 limits exception to unchanged CenterPrimeTail, new CollisionCorrection still full strict flags. Latest state failed.

HISTORICAL_LINT_EXCEPTION=CenterPrimeTail:unnecessarySeqFocus
HISTORICAL_DEPENDENCY_PASS=CenterPrimeTail
371000889add32a5e24e64784d1b63b4f3544915a20a728390c9ce1134c05073  ImbalancedChen/CenterPrimeTail.lean
0d6d07ea26020ad3d66f3dc441fe12bff4f1dabce228febb3ef402ee08ce3f28  ImbalancedChen/CenterPrimeTail.olean
ImbalancedChen/F076V4CollisionCorrection.lean:119:50: error(lean.unknownIdentifier): Unknown identifier `_hz`
ImbalancedChen/F076V4CollisionCorrection.lean:142:4: error: Type mismatch
  (div_le_iff₀
        (have this := ?m.264;
        this)).mp
    hlower
has type
  1 ≤ collisionCorrectionProduct N S * centerPrimeTailCorrection N z
but is expected to have type
  1 ≤ centerPrimeTailCorrection N z * collisionCorrectionProduct N S
'ImbalancedChen.F076V4CollisionCorrection.collision_product_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.F076V4CollisionCorrection.collision_loss_le_tail_error' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'ImbalancedChen.F076V4CollisionCorrection.collision_loss_le_cap' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]


F082 cumulative 70/154, Trace071..090 job 150986194311 in run 49084331257 latest state in_progress. No new acceptance inferred. F078 recovery open; no new numerical certificate, independent serialized replay or formula-ledger change.
