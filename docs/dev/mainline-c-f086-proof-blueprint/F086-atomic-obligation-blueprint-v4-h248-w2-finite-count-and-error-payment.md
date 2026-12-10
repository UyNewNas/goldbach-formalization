# F086 V4 — H248 actual W2 finite-count comparison and error payment

Baseline 1e6a02e652325265c2cd20b394e2d92e28be38af. DESIGN ONLY. Continue E09.W2.20–28, J08–10 in the earlier H248 design; do not rewrite the 36 action bank, 248-generation lineage, K values, actual marked family, n48 grid or endpoint. No Lean edits, no builds. This document gives the finite count/error derivation and its connection to the actual action, not a claim that the full H248 licence is proved.

## 1. Pin actual manuscript and existing source

Paper b09e5791235ea2249ebc100db9d728251b276efa:
- proof-library/source/own-chen-table-insertion-chain-20261009.tex §§2–3, lines 129–339, actual H/h semantics and 36 W2 actions.
- proof-library/source/second-seed-finite-feedback.tex, exact child states and feedback operator (same level Q).
- proof-library/source/second-seed-certified-finite-feedback.tex, finite four-round seed, exact recurrence and positive coefficient.
Production branch:
- P2EnhancedTwentyOneQuotientFinite.lean f59edfe4539d5860560cf9fd7473c7d252abebd6, twentyOne_quotient_finite: fully PARAMETERIZED finite inequality for a<=b<=c<=e<=f. This is the existing arithmetic proof to reuse, no re-derivation of 21-term mother.
- P2EnhancedTwentyOneSameQWeighted.lean 411e5907beaf6938a9c540ea924e9d7b670dc7b2, weighted_sameQ_finite hardcodes second-seed values. Not a theorem for all W2 records.
- P2EnhancedCollisionWeightedBudget.lean, collisionSwitched_le generic in all five cutoffs; weightedCollisions_le is fixed seed.
- P2EnhancedCollisionThetaPayment.lean 7160fd20cfea0ef17a7b844aafac4675f31302fa, collision_coefficient_le, power_log_error_budget, collision_theta_payment (last one fixed seed).
- P2EnhancedTwentyOneSourceComparison.lean ef00638ddeabc6ed41db1218e5942b348944b631, local_bad_primes_le, bad_primes_theta_payment, twentyOne_source_comparison_on_labels (fixed seed).
- P2EnhancedLiteralTwentyOneTerms.lean 5b41f295b8653c59209eab109620791884e80a11, literal_base/single/pair/word_difference, literalCount at correct physical cutoff.
- P2EnhancedLiteralTwentyOneComparison.lean 8d7e8c6aff3cb62b644e98b762ef79d33cd3e35f, masked_local_le_literal_add generic in five cutoffs; twentyOne_literal_comparison_on_labels fixed seed.
- P2EnhancedTwentyOneTrimError.lean, trimExceptions_card_le, literal_sum_le_clean_sum_add; endpoint/square event count (one-sided).
- P2EnhancedTwentyOneManuscriptWords.lean 53219d852c6205796b41e1c792310e1f31e78cbc, manuscriptBox, manuscriptTuples, word_sum_le_manuscriptGamma; do not assume Gamma7/8 same cutoff as Gamma5/6.
- P5OriginalFeedbackDomains.lean bdf75f74c32bd7b7422a925a5e7b556a3e9610e9, W2PairDomain_gates, W2PairDomain_profile_bounds, singletonChildAlpha_eq_ratio and pairChildAlpha_eq_ratio.
- P5OriginalActualTableFeedback.lean 878a5e64f4a25e4074584ed8292503b666c61f44, actualW2Feedback_eq and W2_pair_integral_finite_fubini; these use final H248 data and do NOT establish validity of any old stage.

Source read only: no object/hash-matched receipt obtained. The primary local gap is a small parameter-binding adapter to existing finite lemmas, rather than 36 new arithmetic case proofs. Keep the old seed theorem and its receipts unchanged.

## 2. Exact finite W2 inequality for the actual 36 tuples

Let p=(s,s0,phi1,phi2,phi3) be a literal record of the original bank. Require its recorded rational gates, in particular 2<s<3, s<phi3<phi2<phi1<s0<=5. For each marked parent B=d>0 and Q<=N let R=Q/d>1. Define the five physical cutoffs A=R^(1/s0), B1=R^(1/phi1), C=R^(1/phi2), E=R^(1/phi3), F=R^(1/s). Do not identify the mark B with cutoff B1. All parents and descendants keep total level Q. With 0<eta fixed, require every prime divisor of d >=N^eta and A>=N^eta. Since all five exponents in (0,1), A<=B1<=C<=E<=F<=R<=N. Also d*N^eta<=N follows from N^eta<=A<=R. These are the exact inputs of generic source error lemmas, not conditions about an unweighted density. The finite adopted set permits one eta for the relevant finite depth: if parent L has a fixed positive lower bound, A=N^(L/s0)>=N^(L/5). For ordinary child states verify their own floor separately (do not claim a uniform floor for arbitrary infinite recursion).

For fixed N,Q and a nonnegative finite labelled mark family with d_j and weights sigma_j, use the same normalizer
 Theta = 4*li(N)*sum_j sigma_j*C(d_j N)/(phi(d_j)*log(Q/d_j)).
Let S=sum_j sigma_j/d_j. Existing Theta_lower gives Theta >=2*liuUniversalProduct*N/log(N)^2*S, as long as d_j>0, 1<R_j<=N, N>=4. This covers empty support and zero weights without dividing by Theta.

At each d use twentyOne_quotient_finite:
 5 sourceCount(F) <= quotientLocal(A,B1,C,E,F)+collisionSwitched+Bad_A,F+Bad_A,C+Bad_A,E.
The signs in quotientLocal are +4 base(A), +base(B1), -single(A,F), -single(A,C), -single(A,E), +pair(A,C,A,C), +pair(A,B1,C,E), +all 15 original word occurrences (7..21, 22 actual colour words). Keep the unit terms in these occurrences.

The generic collisionSwitched_le (same word dictionary) gives <=22*(1+log N)^6 * (1/eta)*N/(d*N^eta); for log N>=1 this is <=(1408/eta)*N*log(N)^6/(d*N^eta), by collision_coefficient_le. For the negative-window costs use fourthRowMother_bad_prime_mono at C<=F and E<=F, then fourthRowMother_error_power at (A,F,F) with d<=N and old prime floor. Sum <=(3/eta)*N/(d*N^eta). Neither bound uses the actual seed values.

masked_local_le_literal_add gives quotientLocal <= literalLocal+32*max(1,1/eta)^6*exceptionalOutputs.card. Replace exceptionalOutputs.card by (1/eta+log N/log 2)*N/(d*N^eta), using exceptionalOutputs_card_le, d*N^eta<=N. For log N>=1 the resulting bound is <=C_mask*N*log N/(d*N^eta), C_mask=32*max(1,1/eta)^6*(1/eta+1/log 2). For the LEFT target use literal_base_difference at F, obtaining 5 literalCount(F) <=5 sourceCount(F)+5 exceptionalOutputs.card. The coefficient is 5, not 1. This is a separate reverse-direction payment. Therefore:
 5 literalCount(F) <= literalLocal + [C_coll log^6 N + C_bad + C_mask' log N]*N/(d*N^eta)
 where C_coll=1408/eta, C_bad=3/eta, C_mask'=(32*max(1,1/eta)^6+5)*(1/eta+1/log 2).

Multiply by sigma_j>=0 and sum; all errors are the same expression without 1/d times S. For arbitrary eps>0 apply existing power_log_error_budget separately with m=6,0,1, constants C_coll,C_bad,C_mask', alpha=eta and eps'=2*liuUniversalProduct*eps/3. Take maximum of the three thresholds, 4, and eventual log N>=1. Sum the inequalities and apply Theta_lower, giving
 5 sum_j sigma_j literalCount(N,d_j,F_j) <= sum_j sigma_j literalLocal(N,d_j,A_j,B1_j,C_j,E_j,F_j) + eps*Theta.
No ratio at zero mass, no new analytic PP, no sign error. This is the exact parameterized counterpart of the fixed-seed literal comparison. The original source theorem uses finite labelled sums (multiplicity kept); here the pointwise bound directly sums over labels, so no need to build a duplicate pushforward theorem. If an exact compiled parameterized provider is found, reuse that rather than adding an adapter.

| ID | Complete direct inputs | Single output / derivation |
|---|---|---|
| W2F01 | p's recorded strict order and R>1 | exponent order and A<=B1<=C<=E<=F by rpow monotonicity |
| W2F02 | s>2, Q<=N, d>=1, N^eta<=A | F<=R<=N, d<=N, d*N^eta<=N |
| W2F03 | W2F01, twentyOne_quotient_finite | exact local inequality for actual record |
| W2F04 | W2F02, old roughness, collisionSwitched_le, collision_coefficient_le, log N>=1 | local C_coll bound |
| W2F05 | C<=F,E<=F, d<=N, old roughness, fourthRowMother_bad_prime_mono/error_power | local C_bad bound |
| W2F06 | A<=C, N^eta<=A, masked_local_le_literal_add | quotientLocal upper by literalLocal plus 32*max(1,1/eta)^6 exceptionalOutputs |
| W2F07 | literal_base_difference at F | reverse target payment with factor 5 |
| W2F08 | W2F02, exceptionalOutputs_card_le, log N>=1 | combined C_mask' bound |
| W2F09 | W2F03–08 | single local literal inequality by addition, no target count premise |
| W2F10 | finite nonnegative sigma labels, W2F09 | same inequality after multiplying and summing; factor S |
| W2F11 | 0<eta, eps>0, liuUniversalProduct_pos, three positive constants | three power_log_error_budget calls at m=6,0,1, eps'=2*c*eps/3 |
| W2F12 | W2F10–11, Theta_lower | exact weighted finite W2 literal comparison above |
| W2F13 | original 36 records, verified gate membership | instantiate W2F12 for each record, one maximum threshold at fixed eta; not 36 proofs of mother |
| W2F14 | W2F12, fixed original word domains | retain signed first six and all 15 word occurrences; identify Gamma7/8 as ordinary pair candidates only on their exact domains/cutoffs |

## 3. Exact split and directed use of the finite inequality

Put u=log(q1)/log R, v=log(q2)/log R. For Gamma5 the predicate (v+2u<1) is exactly q2*q1^2<R by positivity/log monotonicity. Partition the ACTUAL finite ordered pair carrier by this test and its negation, so the two sums add exactly, even on equality (in bad side). Do not discard a discrete equality because it has zero continuous measure. Gamma5+ alone uses upper ordinary child. Gamma5- uses literal positive switched receiver with unchanged cutoff A and its own positive mass estimate, using V3 shared positive theorem. Gamma6 keeps A; Gamma7/8 moving cutoff q1, never A. Their original words are respectively [0,0] and [0,1] in four bands (check strict ordering and half-open endpoint convention); moving cutoff is next-to-last of length 2, i.e. first prime. The original half-open word is not automatically equal to the open integral domain. For positive terms upper replacement by clean/open rows requires explicit exceptional cost from trim lemmas; for negative terms lower replacement must be a subset or have its reverse cost paid. The one-sided trim upper lemma cannot directly give a lower bound. For the lower estimate retain the exact half-open singleton sum, or take compact interior and use nonnegative count to lower-bound it; then let compact domains exhaust the source interior by finite-measure convergence. This avoids needing a reversed upper-only trim theorem.

For a fixed action and parent family, keep actual ordinary A(s0), A(phi1), a(rho_u), A(rho_i), with original definitions. Let m1=du/[u(1-u)], m2=du dv/[uv(1-u-v)]. The source §2 normalization follows exactly from parent log(Q/d)=(L log N), child log(Q/(d*q))=(L(1-u) log N), child log(Q/(d*q1*q2))=(L(1-u-v) log N); totient and singular series factors tend uniformly to the original ratios on the compact positive marked boxes, not for arbitrary N-dependent filters. The PNT/reciprocal-prime measure supplies the remaining du/u and du dv/(uv). Thus the denominators are positive on the recorded domains and the ratio of child to parent masses is the stated measure; no factor 2 or extra factorial.

Once the actual ordinary and switched baseline suppliers are proved on these labelled families, denote by P=4H_old(s0)+H_old(phi1)+sum_3 int h_old(rho_u) dm1+sum_4 int H_old(rho_i) dm2. Let B0^+ be the directed upper endpoint for the full ordinary-only normalized RHS (4A+A minus the 3 ordinary lower masses plus the 4 ordinary upper pair masses plus all switched costs, including D5- and units). Actual sign-by-sign use of prior estimates yields 5 Phi_s <= (B0^+-P+o(1))*Theta for fixed positive-mass families. Since A(s)=1, define J0=1-B0^+/5. Dividing by positive scalar 5 gives Phi_s <= (1-J0-P/5+o(1))*Theta. If J0+P/5<0, use the independently proved ordinary upper option H=0 instead. If the integer bank base is <=J0, and its directed feedback integer is <=P/5, monotonicity allows it to be used as a lower bound for the defect. Do not add distinct candidates.

Quantifier caution: source PP error is absolute o(H_N), not a uniform relative o(Theta) for arbitrary moving subsets or families of vanishing mass. For each fixed admitted compact family whose normalized Theta/H_N has positive limit M, eventually Theta>=M*H_N/2, so absolute error <=2*epsilon/M*Theta; choose epsilon after fixing family. For zero-mass or boundary pieces use absolute o(H_N) and no division; use nonnegative positive upper majorant/ordinary admissible estimate to show their contribution vanishes, and retain them in the partition. Finite sum of these estimates gives absolute o(H_N) at the actual root. Do not demand a stronger arbitrary-family relative PP assumption. For integrating a continuum of child arguments, approximate by fixed finite compact boxes with safe one-sided profile and table-cell bounds, prove convergence of the actual kernels, then choose all margins and parameters before N. The piecewise profiles in existing W2PairDomain are candidates for direct reuse; do not assert their integrals from the table numeric proof alone.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| W2F15 | Gamma5 literal pair sum, q1,q2,R positive | exact disjoint split by q2*q1^2<R and >=R, including equality |
| W2F16 | literal Gamma7/8 words and length 2 cutoff | actual q1 cutoff and exact ordered carrier; preserve endpoint error |
| W2F17 | trimExceptions_card_le, literal_sum_le_clean_sum_add, positive terms | one-sided upper replacement and event cost; no reversed claim |
| W2F18 | nonnegative literal singleton, compact interior subset | lower bound for negative rows with sign reversed; limiting compact exhaustion requires measure convergence |
| W2F19 | fixed parent/child Q,d, log multiplication | residual L(1-u) or L(1-u-v) exactly in normalization |
| W2F20 | original positive fixed boxes, PNT/reciprocal sum, singular/totient local factors | actual child masses in m1,m2, with finite refinement and error bounds; shared analytic provider still open |
| W2F21 | fixed positive limiting normalized mass M and absolute PP o(H_N) | valid relative error via Theta>=M H_N/2; no division if mass zero |
| W2F22 | W2F12,W2F15–21, actual baseline upper/lower, actual switched theorem U, old H/h count licence | 5 Phi_s <=(B0^+-P+o(1))*Theta, using exact signs and separate errors |
| W2F23 | W2F22,A(s)=1, scalar 5>0 | actual new defect max(0,1-B0^+/5+P/5) |
| W2F24 | W2F23, directed original ABI base and feedback, target cell comparison | sound write of one actual W2 candidate |
 
W2F20, W2F22 and W2F24 retain genuine open suppliers: no claim of finished W2. Need explicit match of all switched mass kernels D5- and Gamma9..21, unit terms 20/21, source base integer and actual PP in every ordinary retained family. The 36 recorded actions share this derivation. K for old stages, seed K=6.81, W1 K=6.7633 and final W2 K=6.7619 must be bound to their literal stage records; do not silently use one constant for all. V3 positive supplier can be weakened to the appropriate K only after proving its actual family eligibility.

## 4. Status

Design advanced: a concrete finite W2 comparison with explicit error constants and reverse target factor 5, correct Gamma5 split, correct ordinary child cutoff and exact sign assembly. No new Lean proofs or certification. Reuse cost: existing generic finite mother + collision/mask/trim suppliers and one small parameter adapter vs re-proving all 36 actions; choose reuse, subject to actual exact type/build audit. The existing fixed-seed theorem alone is insufficient, and the shared distribution/positive theorem still not proved. Further unresolved: seed licence and actual four-round feedback, W1 comparison, Buchstab actual signed licence, W2F20/22/24, stage-specific directed recurrence, n48 and ordinary jointAP. No bulk job. S1 unmasked count and original paired terminal both OPEN. Construction LOCKED until full derivation freeze. Newly accepted Lean nodes: 0; new closed F formula: 0.
