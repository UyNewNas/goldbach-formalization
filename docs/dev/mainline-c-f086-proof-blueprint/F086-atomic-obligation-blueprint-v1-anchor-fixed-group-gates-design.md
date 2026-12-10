# F086 v1 — P08.G24 anchor-fixed whole-box gates and relaxed support design

Baseline 64d8eb6b40ed18e67b241ca0a6e33affea18b36a. Design only, no Lean edits/build. Original F086 and actual common-beta ALL16 coefficient unchanged. This replaces the *candidate route* of replaying the greedy branch on every real upper endpoint, not the original physical construction, coefficient or formula. New suffixes refer to design obligations, not accepted declarations. Original source chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa/proof-library/source/distribution-prime-product-completion-20261010.txt blob 5e59d2881181b29446e5786584d6442e7a96fe04, sections 1 (i)–(iv), 3 (T),(C), 4 (S). In particular section 3 explicitly permits a partition changing with LENGTH or atom but not with a summation integer or error sign.

## 1. Exact inspected suppliers and missing edges

All source-only; receipt/olean/axioms not established.
- P5OriginalJointPresievedArithmeticSupport.lean blob 3e7ec04a2f36f65587a6f8d1ebddb472c33084c6, actual_joint_arithmetic_support: for N>1, eta>0, nu0>0, epsilon>0, epsilon<epsilonBudget, actual jointPresievedSigma nonzero, obtains q>0, Squarefree q, q.Coprime N, |rho(q)|<=1, q<N^(153/256). This is stronger than merely a bound on q from a centre payment. Apply on a genuine active anchor.
- P5OriginalJointPresievedCompiler.lean blob 33d6ed92c8b17a916a8bd5da97622cc6ce6f7f59, jointSigma_zero_off_support, joint_modulus_injective, jointSigma_eq_row, joint_exact_pushforward. Injectivity is on actual jointMarks with common w<=Z; no claim for arbitrary relaxed tuples.
- P5OriginalJointCommonBetaModel.lean blob 5f36a73b7b1adcbf479cd3413d55ee25dfa6338d, parameters_on_joint_row, joint_row_coprime_prefix. Actual row has w<=Z<=N^(59/250), ell<=delta/8; prefix coprime to residual using lowered sieve support and Z<=last marked prime.
- P5OriginalPresievedActiveDeltaFactors.lean blob d39a554ce2cccd698b082e0ad3b9fe019b68d3ec, active_original_presieved_delta_factors.
- P5ZU1011OriginalFifteenJointSmallBeta.lean blob 1eb6b9825d342ecadb4518874dc8848e5ff96ff1: attachedFactors literally (abc.1,abc.2.1,e*abc.2.2) where abc=factors p B eta N A t d.
- P5OriginalJointPresievedWFactors.lean blob 6c60b2f5ff352ecff5b1f305c9612323973cf869, active_joint_W_mark_factors returns e,d and exact W attachedFactors; P5ZU1011OriginalW16JointSmallBeta.lean blob 78ecee4bce3a6fcc05b3e723bd00a584beb31d56, fixed_beta_attached_monomials, actual e attachment and positive monomials. P5OriginalPresievedWCanonicalTail.lean blob 0ebce23ade2d9bdc5dfefea1d8ff6f5b3e0b8925, canonical_slots_eq_native_residual; exact native tail order.
- P5OriginalAllSixteenPresievedEndpointGates.lean blob 49d3601aa9112896c2c1832bd80bb1f08d1bac1f: actual_all16_reserved_factors is PRIVATE; both branches actually choose the above attachedFactors, but its exported existential does NOT retain e-in-third or the mark identity. Preserve existing API; a minimal strengthened result retaining constructor witness/provenance, or a local sibling derived from identical proof, is needed. Do not assume an arbitrary existential triple puts e in group3. Reuse source proof and its thresholds; no duplicate greedy arithmetic.
- P5PresievedFixedGroupBetaEndpointRatios.lean blob 4e624bea908ffc5617f7e190540cbc29b5f5cb1a: assignedProduct, fixedEndpoint, actual_fixed_group_endpoint_ratios, exists_actual_coefficient_fixed_box_length_threshold. Last result requires encoding of the particular existential witness; use only at anchor. It does not expose witness identity with the strengthened constructor supplier, so simply applying its existential to an independently chosen triple is invalid. Minimal endpoint gate adapter must use SAME witness.
- P5ZU1011OriginalFifteenMediumNumericGates.lean blob 2f1d3adac0361c0fbebaa57605ade4ee341e414a, NumericGates, analytic_choice_bounds. zeta=kappaMax/16, sigma=zeta/2000, endpointTau=zeta/1000, 0<zeta<=1/128. This coarse bound alone does not imply original long-branch budgets 40*zeta+3*Theta_loc/2<1. Actual original parameter compatibility remains mandatory.

## 2. Anchor lemma: mathematical statement and why it is enough

Fix the actual owner, policy, rank r, finite Cartesian prime labels, common beta type and support, and local HB length chart (x,U). Fix N>1, w=N^(nu0 epsilon^2), B=N^ell, ell=nu0 epsilon. One box must have an exact coefficient decomposition independent of the grouping: for valid distinct slot words its coefficient is the original signed scalar times the actual product weights, subject only to explicitly tracked global squarefree filter. This is the P09/T10–12 and P07 input, not established by an anchor. Each marked slot p_i has literal half-open interval [N^l_i,N^u_i), positive, 0<=u_i-l_i<=mesh. Residual labels may repeat only with the exact ordered-to-unordered conversion (section 5). For anchor valid word v0=(t0,d0,e0) in this same box require jointPresievedSigma(q0)!=0, q0=fullPrefix(t0)*d0*e0. If no such anchor exists, omit only an atom proved identically zero termwise by the original exact pushforward, not one with vanishing total signed sum. The complete coefficient identity is checked independently.

Choose a genuine licensed attached triple (a0,b0,c0) for anchor q0 and A=innerQuery x U zeta, with underlying triple (a0,b0,c0') of product fullPrefix(t0)*d0 and c0=e0*c0'. Since q0 is squarefree, its factors are pairwise coprime, and the actual distinct prime occurrences in the anchor determine ONE group word by prime divisibility. Fix this word for the whole box. Other tuples need not use the same original greedy algorithm branch. They only need the same fixed groups, the exact coefficient identity and the NumericGates on common group scales. This is precisely the licence required by the medium estimate; no stronger pointwise constructor identity is required for those tuples.

Let F_g=fixedEndpoint(...,g) be the group upper endpoint including N^ell only for g=2. At anchor, assignedProduct(v0,g)=a0,b0,c0 respectively and assignedProduct(v0,g)<=F_g<=N^tau*assignedProduct(v0,g) if ell+(4+r)mesh<=tau, tau=endpointTau. Thus the actual endpoint theorem, with the SAME witness, gives NumericGates at F_0,F_1,F_2. For ANY tuple in the box (even after relaxation of global squarefree, if local prime factors and beta ranges unchanged), assignedProduct(v,g)<=F_g. Choose lower dyadic length Q_g of the actual assigned group product. Every nonzero factor lies in [Q_g,2Q_g), Q_g<=F_g. All powers of Q_g in NumericGates are positive, so all four strict inequalities persist. No group choice depends on a modulus summation variable.

This avoids endpoint branch-stability or real-to-integer rounding as a mathematical prerequisite for G24. It does not avoid the same-witness type bridge, exact Cartesian atom factorization, or source boundary control.

## 3. G24 exact derivations and inputs

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P08.G24.A01 | actual atom with fixed labels and termwise original coefficient support; finite nonempty set of active words | choose least active word by a fixed lexicographic order; depends only on N, atom and prescribed chart data, before error summation |
| P08.G24.A02 | A01, actual word coefficient nonzero, jointSigma_eq_row and joint_modulus_injective on actual marks | q0 is active in true jointPresievedSigma; no inference from a relaxed convolution value |
| P08.G24.A03 | A02, actual_joint_arithmetic_support with all common parameter hypotheses | q0 positive, squarefree, coprime N and q0<N^(153/256); reuse existing declaration after receipt audit |
| P08.G24.A04 | A02, actual mark data, actual small/rough split, canonicalSlots_prod | q0=e0*fullPrefix(t0)*product residual canonical slots; e0>=1 and beta active |
| P08.G24.A05 | A04, original jointSelector prime distinctness and canonicalSlots_prime_data/nodup, A03 | full 4+r anchor prime list consists of distinct primes; disjoint from e0 by squarefreeness of full product |
| P08.G24.A06 | A02, actual policy, original ordinary/W constructor from active_original_presieved_delta_factors or active_joint_W_mark_factors, original A range and common kappa | actual attached triple a0,b0,c0 with c0=e0*c0' and a0*b0*c0'=fullPrefix(t0)*d0, original three reserves; requires retaining exact witness in existing endpoint proof |
| P08.G24.A07 | A06, A03 | all three underlying factors positive and pairwise coprime: each divides squarefree product and any shared prime would square-divide it |
| P08.G24.A08 | A05, A06–07, prime p_i of anchor list | exactly one of a0,b0,c0' divisible by p_i: prime divides product, and at most one by coprimality |
| P08.G24.A09 | A08, finite index list | define GP and GR by unique group for each indexed prime; covers every slot exactly once, including empty groups; maps fixed after anchor choice |
| P08.G24.A10 | A05–09, unique prime factorization | product of anchor slots in group0 equals a0: same prime divisors and both squarefree; empty product=1 |
| P08.G24.A11 | A05–09, same argument | product in group1 equals b0 |
| P08.G24.A12 | A05–09, same argument | product in group2 before beta equals c0' |
| P08.G24.A13 | A10–12,A06, assignedProduct definition | assignedProduct(anchor,g) equals designated attached triple for g=0,1,2, multiplying e0 once in group2 |
| P08.G24.A14 | A13, actual fixed group endpoint ratios theorem, anchor literal prime box membership, beta active, ell+(4+r)mesh<=tau | triple coordinates <=F_g<=N^tau times triple coordinates; existing theorem requires jointSelector and exact cap,w,Z label membership |
| P08.G24.A15 | A06,A14, actual common endpoint reserve proof with SAME constructor witness, D=F, 1<=F | NumericGates(N,x,U,F_0,F_1,F_2,sigma); the current existential endpoint API is insufficient until A06 witness is retained; no circular NumericGates assumption |
| P08.G24.A16 | A09, any actual/relaxed tuple with same per-slot upper bounds and 1<=e<=N^ell | assignedProduct(v,g)<=F_g by product monotonicity; distinctness not needed |
| P08.G24.A17 | A16, positive integer group product | unique dyadic owner j>=0 with 2^j<=assignedProduct<2^(j+1), includes group value1 |
| P08.G24.A18 | A17,A16 | 1<=Q_g=2^j<=F_g; same bound for every nonzero factor in that owner |
| P08.G24.A19 | A18,A15 | gate1 Q0<U*x^(-sigma) by transitivity |
| P08.G24.A20 | A18,A15,U>0 | gate2 U^2 Q1 Q2^2 < x^(1-8*sigma) by monotone factors |
| P08.G24.A21 | A18,A15,N>0,U>0 | gate3 N^(7/32) U Q0 Q1^5 Q2^2 < x^(2-15*sigma) by monotone factors |
| P08.G24.A22 | A18,A15,U>0, exponents 73/16 and 39/16 positive | gate4 U^(23/16) Q0 Q1^(73/16) Q2^(39/16) < x^(2-15*sigma) by rpow monotonicity |
| P08.G24.A23 | A19–22, NumericGates definition | exact conjunction at lower dyadic lengths for actual MediumAdmissible numeric consumer |
| P08.G24.A24 | A17, existing factorCarrier is closed Icc | multiply each gamma by half-open owner indicator Q_g<=q<2Q_g; summing owners recovers gamma without overlap, norms preserved |
| P08.G24.A25 | A09 fixed word, A24, three-variable Dirichlet convolution distributivity | exact sum of dyadic triple convolutions once original tensor identity P09 is proved; retain scalar once; no claim for coupled non-Cartesian atom |

A06/A15 are a targeted source-interface design, not ready Lean leaves until exact strengthened type and proof-body sharing choice are recorded. Existing private actual_all16_reserved_factors and endpoint_gates_of_reserves already perform the physical reserve and endpoint algebra; expose provenance in the same proof rather than recomputing P08.G11/G15–17 on real endpoints. Verify original W attachedFactors definition (import P5ZU1011OriginalW16NearCapSmallBeta) directly before construction. All upstream original constructors still need acceptance, but no new analytic theorem is proposed by A01–25.

## 4. Actual relaxed complete support — direct original cap payment

Use theta0=153/256 from actual_joint_arithmetic_support, not an arbitrary physical density cap. Put m=4+r<=4+R. Since groups partition slots and beta endpoint appears only once,
F0*F1*F2=N^(sum_i u_i+ell).
At anchor q0=e0*prod p_i>=prod N^l_i (e0>=1). Consequently product of F_g <= N^(ell+m*mesh)*q0<=N^tau*q0. Thus ALL relaxed group triples supported in the same box satisfy q<N^(theta0+tau), even with repeated rough primes. No additional hard product filter needed. This is a GLOBAL endpoint product budget, not 3*tau.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P08.G24.S01 | A09, fixedEndpoint definition, disjoint exhaustive groups | sum over g of group exponents = sum_i u_i+ell; beta attached once |
| P08.G24.S02 | S01,N>1, real rpow additivity | F0*F1*F2=N^(sum_i u_i+ell) |
| P08.G24.S03 | A04, lower box bounds at anchor, e0>=1 | N^(sum_i l_i)<=q0 |
| P08.G24.S04 | S02–03, sum widths<=m*mesh, common width budget | F0*F1*F2<=N^tau*q0 |
| P08.G24.S05 | S04,A03, all relaxed per-slot upper bounds | complete relaxed modulus q<=product F_g<N^(theta0+tau) |
| P08.G24.S06 | theta0=153/256, tau=zeta/1000, 0<zeta<=1/128 | theta0+tau<=153/256+1/128000=76501/128000<3/5 (exact rational arithmetic) |
| P08.G24.S07 | c>0, local scale x>=c*N^(1-kappa0), choose theta_loc with theta0+tau < (1-kappa0)*theta_loc and theta_loc<3/5 | eventually N^(theta0+tau)<=x^theta_loc by strict exponent gap, fixed c absorbed uniformly |
| P08.G24.S08 | S05,S07 | entire relaxed coefficient support <=x^theta_loc, preserving actual original coefficient on physical support |
| P08.G24.S09 | S08 and 20*zeta+theta_loc<1, 40*zeta+3*theta_loc/2<1 | original one-/two-long budgets apply. OPEN: need actual admissible joint parameter choice, not implied by S06 alone |
| P08.G24.S10 | S05,N>1, fixed m, theta0+tau<1, Q_g>=1 | at most 1+floor(log_2(N^(theta0+tau))) owners per group, cube for triples |
| P08.G24.S11 | fixed rank and finite labels, one chosen group word per atom, S10 | only polylogarithmic length blocks, scalar norm per undivided atom preserved; no growing number of arbitrary tuple-specific atoms |

S07 can choose smaller width budget and kappa0 before N if consistent with the original existential choices; must check exact source quantifier order. S09 may require sharper actual zeta bound or the original separately chosen compatible length parameter. Do not simply declare zeta smaller while keeping a chart window/licence that was proved only for the former value. A09/S08 now provide the intended mathematical mechanism for the relaxed cap needed in previous P09.T17–23 and P13.F20/F21. Not yet a compiled supplier.

## 5. Tied labels / coefficient boundary: what is and is not solved

A09 can assign two equal LABEL occurrences to different groups. The primes of the anchor are distinct, so its divisibility assignment is still unique. The grouping itself does not impose ordering on other word occurrences. If an exact atom is unweighted within equal-label residual slots and every sorted residual vector in the box satisfies the original gates, then remove the decreasing-order condition by division by product_I m_I!. Proof: for distinct primes with fixed product and disjoint labels, the sorted residual word is unique; permuting within each label block gives precisely product_I m_I! words, all with same original coefficient. Cross-label strict order follows from disjoint ordered half-open intervals; within label sorting never leaves its box. Full original gates must be proved for the sorted word via upper-cube endpoint bounds, even with ties. This is different from asserting original_upper_on_fine_box directly on an arbitrary unordered word (that theorem requires strict separation of every pair of slots).

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P09.T12.A01 | residual labels in descending interval order, disjoint half-open alphabet, squarefree distinct residual primes | sorting primes inside each repeated label block yields one strictly descending residual vector |
| P09.T12.A02 | A01, endpoint vector u in same descending label order, per-slot upper bounds unchanged after sorting | sorted actual log coordinate<=u_i for every i |
| P09.T12.A03 | A02, all original total and even-index cube inequalities hold strictly for u, each cube is sum with nonnegative coefficients | corresponding strict total/cube tests for sorted actual vector |
| P09.T12.A04 | A01–03, original_upper_prefix_iff_log exact source hypotheses, positive primes, N>1 | actual sorted residual native admissibility; need verify exact gate lemma and all original selected/W gates if they depend on ordering |
| P09.T12.A05 | disjoint labels, fixed residual multiplicities m_I, distinct primes | all residual words with same product are permutations within label blocks, exactly product_I m_I! words |
| P09.T12.A06 | A04–05, actual residual sign (-1)^r and common beta chosen for fixed rank sign, literal coefficient constant on these permutations | residual coefficient after normalization by product_I m_I! equals canonical sorted coefficient for each product; marks not permuted |
| P09.T12.A07 | A06, actual four marked slot restrictions independently valid over box, original geometric weight/owner/policy/cutoff/retention constant or separable and symmetric in residual repeats | combine normalized residual coefficient with marked slots without changing restoring scalar |
| P09.T12.A08 | A07, A09 of G24, exact group factorization | original squarefree-filtered tensor identity; groups need not individually respect sorted order |
| P09.T12.A09 | A08, global squarefree relaxation only, actual local prime universes and beta disjointness retained | collisions paid by previously designed P09.T17–23 using new support S05/S08 |

A03 requires ALL relevant endpoint gates; it does not derive them from one active anchor. A06–07 require exact symmetry, not merely smooth weights. If weighted residual occurrences differ, prove actual weighted permutation identity (or symmetrize with fixed finitely many products, checking gate/endpoint invariance); if a box crosses a source inequality or mask, keep it in P07 boundary rather than silently enlarge original support. Marked order is not normalized by the residual factorial. ActualPrimeLabelBlocks_moebius_fibre_normalized is a candidate reuse only after literal hypotheses match. A04/A07/P07 remain open. Thus this design provides the precise tied-label interior route but not complete sharp arithmetic atom decomposition.

## 6. Construction gate and remaining blockers

G24 pointwise greedy branch stability is not necessary under anchor route, so do not add G13/G14/G15/G16/G17 proof duplicates solely for real upper endpoints. Preserve original natural factorization proofs and historical receipts. Before marking G24 ready: bind A06/A15 to one exact retained witness (same q, t,d,e, A and chart); verify actual beta disjointness and box termwise identity; bind all whole-box endpoint gates and exact cutoff owners; prove S07/S09 parameter compatibility; inspect true kernel objects. Still open: P07 sharp arithmetic boundary, P09 actual full tensor coefficient, P10/P16 true AP/PP transfer, shared P15.M14 (B real spectral estimate), actual H248/E09/E10 and n48 certificate/terminal D/F/R. No new Lean statement, no new axiom, no compilation, no formula closure. This is not a frozen construction DAG. DESIGN_OPEN / NOT READY.
