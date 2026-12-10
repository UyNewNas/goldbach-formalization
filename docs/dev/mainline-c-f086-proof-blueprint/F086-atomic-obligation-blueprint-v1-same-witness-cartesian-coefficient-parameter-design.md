# F086 v1 — same-witness endpoint adapter, ALL16 Cartesian coefficient, common parameter closure

Baseline 747532d61ecceae5275d81681a6f0a0f7caf38f2. DESIGN ONLY; original F086 (joint U10+U11, full negative domains, same saved upper endpoint) unchanged. This closes explicit mathematical subchains of G24.A06/A15/S07/S09 and T12.A04/A06, not the full F086 design. No Lean code or verification. Source identity: distribution-prime-product-completion-20261010.txt blob 5e59d2881181b29446e5786584d6442e7a96fe04, sections 1,3,4; current formalization source pinned at baseline. Prior docs: anchor-fixed-group-gates, collision-and-fourier-moment-closure. Do not regenerate proofs already accepted.

## 1. Sources actually inspected

- P5OriginalAllSixteenPresievedEndpointGates.lean 49d3601aa9112896c2c1832bd80bb1f08d1bac1f: PRIVATE actual_all16_reserved_factors, endpoint_gates_of_reserves, eventually_endpoint_power_in_chart; exported exists_actual_all16_endpoint_medium_threshold. Its threshold algebra is independent of the extracted factor identity. The witness itself must remain inside the same existential.
- P5OriginalPresievedActiveDeltaFactors.lean d39a554ce2cccd698b082e0ad3b9fe019b68d3ec: active_original_presieved_delta_factors. P5OriginalOrdinaryPresievedActiveRange.lean: active_physical_factors exposes actual mark (t,r) and e,d with r=e*d, q=fullPrefix(t)*r. Ordinary source uses tuples (strict policy.val<15); do not pass W to it.
- P5ZU1011OriginalFifteenJointSmallBeta.lean 1eb6b9825d342ecadb4518874dc8848e5ff96ff1: attachedFactors unfolds to let abc:=factors p B eta N A t d; (abc.1,abc.2.1,e*abc.2.2).
- P5OriginalJointPresievedWFactors.lean 6c60b2f5ff352ecff5b1f305c9612323973cf869: active_joint_W_mark_factors. P5ZU1011OriginalW16NearCapSmallBeta.lean 7ecd85f578f4f78ca75f198083a23e6a35ad5387: attachedFactors unfolds to let abc:=completedFactors B eta N t A tail; (abc.1,abc.2.1,e*abc.2.2). P5OriginalPresievedWCanonicalTail canonical_slots_eq_native_residual already supplies literal tail order.
- P5OriginalJointPresievedArithmeticSupport.lean 3e7ec04a2f36f65587a6f8d1ebddb472c33084c6: actual_joint_arithmetic_support gives q>0, Squarefree q, q.Coprime N, |rho|<=1, q<N^(153/256).
- P5OriginalOrdinaryPresievedSigma.lean a840ccb60f4f7fa37157113429bdd14cafb12189: rowSupport, rowCoefficient, rowCoefficient_abs_le_one. P5OriginalJointPresievedCompiler.lean 33d6ed92c8b17a916a8bd5da97622cc6ce6f7f59: jointMarks = ordinaryTuples.sigma rowSupport, jointSigma_eq_row, joint_modulus_injective, joint_exact_pushforward. The W mark uses the SAME presieved row definitions, not a separate coefficient.
- P5ZU1011OriginalSixteenJointNearCapCompiler.lean eaf485a11b94bb3a6cdcc7ffe9259715d64785f0: Z=rowZ(selectedPolicy)(ownerBox), D=rowD(...), compiled_static_on_cell, compiled_legality. P5ZU1011OriginalMaskSmoothBoxRealization.lean 2c295982fd494269b89bc9de6fe5fb1d1c6a37f8: original_native_row_on_inner_atom freezes native row support/coefficient; presieved row is frozen directly by unfolding Z,D,cap instead.
- P5OriginalOrdinaryCommonBetaModel.lean 062a935a81b24f3a5c92cebc38147c2057f5d6a6: presieved_coefficient_value, commonSmallWeight (choice by sign of roughWeight). P5OriginalPresievedRoughPrimeSlots.lean 372f8d4fe33135f96ee899654d11131e903a5c1e: canonicalSlots, canonicalSlots_prod, roughWeight_eq_slot_sign. P5OriginalPresievedRoughSlotCoefficient.lean fe5a10c469ed6fcd15654c1d887af3a8fa6e76bb: presieved_row_eq_signed_slots; its outer actual_presievedSigma_slot_realization is ordinary15 only, but its row lemma is not restricted to policy.
- ActualUpperPolicyFiniteBridge.lean fb2a942c0059ae00f967696409aa37c6780b6d98: fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained. OrdinaryRosserFirstExitPolicy.lean 3e1d8b7d0b329ddb6f22876fcc328828702b885f: ordinaryParityRosserRetainedModuli_eq, mem_ordinaryRosserRetainedModuli_iff. These give the reverse inclusion from literal squarefree gated vectors to fixedRoughSupport, not only active -> gates.
- P5ZU1011OriginalW16SmallBetaMonomials.lean fd73046bbd61c0d490c4d535791f8fa3d93313a7: SmallBetaActive, active_small_beta_data.
- P5ZU1011SameRhoCompleteScaleSupport.lean a5842dca47c97d52b033bf224d2b0071c7ad85a3: common_kappa_bound (requires nonempty selectedCells), localCeiling=1199/2000, original_trim_power_gap. It applies the actual finite-bank bound delta<=3/4096. Its exported sameSigma result is for old native sigma; reuse only scalar/common bank proof, not the old coefficient.
- P5OriginalOrdinaryPresievedDensityComparison.lean 57e0c3726be97ab370ea753530aa851d31693ed4: exists_common_beta_ordinary_density_comparison nu r reserve epsilonMax with ANY positive epsilonMax. P5OriginalJointCommonBetaModel.lean 5f36a73b7b1adcbf479cd4413d55ee25dfa6338d: exists_original_joint_common_beta_model uses the above at epsilonBudget, joint_density_eq_rows and parameters_on_joint_row. Strengthen epsilonMax at the original existential choice, not afterwards. P5OriginalCommonBetaActualParameters.lean 34c2aaf463973481c0f3d3f0561a5604ad4d3fd7: epsilonBudget_pos.

All cited modules are source identity, not proof receipts. No formal acceptance inferred.

## 2. Minimal same-witness adapter (G24.A06/A15)

Only one extra fact is actually needed from the old existential: the actual small factor divides the third factor. Do NOT expose an entire factorization API, or redo greedy partition. A concrete candidate strengthened statement in existing endpoint module:
- Input unchanged common n, eta, nu0, epsilon, c,C,kappa,kappa0 hypotheses from exists_actual_all16_endpoint_medium_threshold; same threshold before N,x,U,E,q.
- At each existing q nonzero, add an actual displayed mark t,r, e in small support and d in fixed rough support, q=fullPrefix t*(e*d), and e divides c in the output. The previous a*b*c=q and universal Q1,Q2,Q3 endpoint conclusion remain literally unchanged. If using a known anchor mark instead, take its t,r,e,d and prove identity by injectivity below; do not ask caller for any factor license.
- Strengthen private actual_all16_reserved_factors first with these witnesses, then preserve them through the existing endpoint threshold proof. Keep original exported theorem as projection; its consumers need no rewrites. Do not change existing accepted source objects until design complete and dependency audit. This is an exact edit design, not written Lean.

| ID | Direct inputs | Single output / proof operation |
|---|---|---|
| P08.G24.W01 | q active, jointSigma_zero_off_support, jointSupport=image modulus jointMarks | extract original mark m=(t,r), q=fullPrefix t*r |
| P08.G24.W02 | W01, jointMarks membership, parameters_on_joint_row | t in ordinaryTuples (ALL16), r in actual rowSupport, w<=Z for all t |
| P08.G24.W03 | W01–02, policy.val<15, jointSigma_eq_row, ordinary presievedSigma_eq_row | q active in ordinary15 presievedSigma; exact same row and q as private actual_all16_reserved_factors proof |
| P08.G24.W04 | W03, actual ordinary delta factors supplier, actual common ell<=delta/8, 1<=A<=N^(1/3), kappa<=delta/64 | actual ordinary t',e,d and attached triple a,b,c, q=fullPrefix t'*(e*d), three original reserves |
| P08.G24.W05 | W04, actual small/rough support membership, rowSupport definition | (t',e*d) belongs to jointMarks; prove membership via actualSmallRoughModuli definition/product introduction, not from nonzero by arbitrary support inclusion |
| P08.G24.W06 | W05,W01, joint_modulus_injective with common w<=Z | t'=t and e*d=r |
| P08.G24.W07 | W04, literal ordinary attachedFactors definition | e divides c by witness abc.2.2 |
| P08.G24.W08 | W01–02, policy.val not <15 | policy=wPolicy by Fin 16 ext and value=15 |
| P08.G24.W09 | W08,W02,q nonzero, active_joint_W_mark_factors | actual e,d, r=e*d, original W attached triple and reserves for actual A, kappa |
| P08.G24.W10 | W09, literal W attachedFactors definition | e divides c by witness completedFactors.2.2 |
| P08.G24.W11 | W04/W09, delta>=1024*zeta and existing private actual_all16_reserved_factors reserve conversion | common 1-4*zeta, 2-4*zeta, 2-4*zeta powers, preserve a<=A, positivity, exact product; existing proof already contains these exact comparisons |
| P08.G24.W12 | W06–07 or W09–10, W11 | strengthen private existential with mark, e,d and e dvd c; keep same proof body branch outputs |
| P08.G24.W13 | W12 and existing exists_actual_all16_endpoint_medium_threshold proof | retain witnesses in the obtain/refine at its only use of private factor supplier; all existing power comparisons and endpoint_gates_of_reserves unchanged |
| P08.G24.W14 | W13, positive e,c, e dvd c | choose c'=c/e natural with c=e*c'; c'>0 |
| P08.G24.W15 | W13–14, q=fullPrefix t*(e*d), e>0 | cancel e in a*b*c=q to obtain a*b*c'=fullPrefix t*d |
| P08.G24.W16 | actual anchor with same q, W13 mark membership, joint_modulus_injective | anchor t,r equals extracted t,r |
| P08.G24.W17 | W16, anchor e0,d0 and W13 e,d supported respectively small and rough universes separated by w; e0*d0=e*d | e0=e and d0=d by uniqueness of prime factors below w vs at/above w (unit included); inspect existing smallRoughRho uniqueness lemma before writing |
| P08.G24.W18 | W15–17, original A09–A13 group word, exact beta e0 | anchor assignedProduct = SAME a,b,c witness from W13, not another existential |
| P08.G24.W19 | W18, actual_fixed_group_endpoint_ratios (anchor membership, active beta, width budget) | a_g<=F_g<=N^tau*a_g; implies allowed 2*N^tau upper by nonnegativity |
| P08.G24.W20 | W13 universal endpoints, W19 | NumericGates at F_g from SAME witness, ready mathematical bridge for A15; old exists_actual_coefficient_fixed_box_length_threshold need not be duplicated |
| P08.G24.W21 | W20, A16–25, original exact coefficient decomposition | medium numeric gates for every actual dyadic factor triple; still not actual RestrictedMediumTarget |

Note W05/W17 require exact library declaration names and source types before freeze; their elementary derivations are product membership and disjoint prime supports. W04/W09 reuse actual original constructors; neither group replay nor stronger factor theorem is necessary. Do not claim proof already compiled.

## 3. Common parameters: close S07/S09 without weakening the original gates

Original numerical choices zeta=kappaMax/16, sigma=zeta/2000, tau=zeta/1000 are kept. If active q exists, from W01–02 its owner selected; selectedCells nonempty. Apply common_kappa_bound with kappa=(kappaMax n eta : R), reflexive inequality. Therefore zeta<=3/4194304, tau<=3/4194304000. This is the correct nonempty-bank bound; do not use it on empty bank's 1/8 default.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P08.G24.P01 | W01–02, tupleTag!=0 from ordinaryTuples filter, owner_mem_selected | selectedCells n nonempty whenever actual active atom exists |
| P08.G24.P02 | P01, common_kappa_bound eta with kappa=kappaMax and le_rfl | kappaMax<=3/262144 |
| P08.G24.P03 | P02, literal zeta,sigma,tau definitions | 0<zeta<=3/4194304, tau<=3/4194304000; sigma positive from analytic_choice_bounds |
| P08.G24.P04 | kappa<=sigma/200, 0<kappa0<kappa/(4*(1+kappa)), P02–03 | kappa<=3/262144 and kappa0<1/10000, by kappa0<kappa/4 |
| P08.G24.P05 | theta0=153/256, localCeiling=1199/2000, P03–04 | theta0+tau <=153/256+3/4194304000 < (1-1/10000)*(1199/2000) < (1-kappa0)*localCeiling by exact rational comparison |
| P08.G24.P06 | P05, c>0, x>=c*N^(1-kappa0) | eventually N^(theta0+tau)<=x^localCeiling via existing eventually_const_mul_rpow_le_rpow and same proof as exists_original_completeScale_threshold; one threshold before N,x,atoms |
| P08.G24.P07 | S05,P06 | actual relaxed q<x^localCeiling, no extra sharp truncation |
| P08.G24.P08 | P03, localCeiling=1199/2000 | 20*zeta+localCeiling <=20*3/4194304+1199/2000 <1 |
| P08.G24.P09 | P03, localCeiling=1199/2000 | 40*zeta+3*localCeiling/2 <=40*3/4194304+3597/4000 <1 |
| P08.G24.P10 | P07–09, actual original one-/two-long chart support and coefficient norms | both original numerical long-branch inequalities hold for relaxed cap; actual analytic branch proofs still required |
| P08.G24.P11 | selectedCells empty, jointSigma_zero_off_support, W01,P01 by contradiction | jointPresievedSigma identically zero for all E,q; no nonempty anchor/medium branch; separate fallback source not set to zero |
| P08.G24.P12 | original a_star of the particular chart, P03 | zeta<a_star/100 if a_star>300/4194304 (e.g. 417/5000 for fallback marked primes); actual ordinary prime lower cutoff still must be bound, not inferred for all primes |
| P08.G24.P13 | epsilonBudget_pos, tau>0, nu0>0 | epsilonMax'=min(epsilonBudget n eta nu0, tau/(2*nu0))>0 |
| P08.G24.P14 | P13, exists_common_beta_ordinary_density_comparison nu0 ((59/250)/nu0) reserve epsilonMax', positive reserve | choose one epsilon<epsilonMax' before N, with same absolute density comparison for all cap,z,L; do not take an already chosen epsilon and replace it |
| P08.G24.P15 | P14, eps<epsilonBudget, original parameters_on_joint_row | all original common beta legality unchanged, ell=nu0*eps<tau/2 |
| P08.G24.P16 | P14–15, existing joint model density proof after obtain epsilon | repeat identical joint_density_eq_rows and hbound applications to same rho; original pointwise upper, centre, density compare retain exact constants and masks; only change epsilonMax argument and record ell bound |
| P08.G24.P17 | omega=nu0*eps^2>0, active anchor squarefree q and all residual p>=N^omega, d divides q | N^(omega*r)<=d<=q<N^theta0, hence r<theta0/omega; choose R=ceil(theta0/omega) before N, covers ALL16 active ranks without using ordinary-only actual_rough_rank_bound on W |
| P08.G24.P18 | P15,P17 | mesh=tau/(2*(4+R))>0; may refine further; ell+(4+r)*mesh<=tau for all r<=R |
| P08.G24.P19 | P14–18, fixed maximum HB rank and divisor exponents | choose kappa<=min(sigma/200,1/(2*K_mom), original permitted cap), positive; then kappa0 in original positive interval; all before N |
| P08.G24.P20 | P19, actual original chart constants, error accuracy, thresholds from previous stages | take common max threshold; no dependence on later N, E of actual fixed family, tuple, Fourier height, q or signs |

P05/P08/P09 settle previous numeric compatibility question with actual stronger bound rather than shrinking zeta. P14–16 require preserving any other actual consumers of chosen beta; if current accepted terminal has a fixed epsilon rather than existential, do not replace that input without checking it already meets width budget or proving a revised shared existential model. No numerical endpoint or physical density level changed. P12 still needs real ordinary chart support (and original trim if excluding small outputs); only fallback lower prime range explicitly justified here.

## 4. T12 exact clean Cartesian ALL16 coefficient, including tied rough labels

Fix actual owner j, policy p, geometric mark atom whose nonzero prefix support lies wholly inside the legal jointSelector/ordinary region with all original gates, source mask and owner fixed. Marked coordinate sets P_i use literal disjoint ordered intervals and prime/coprime-to-N restrictions; for interior distinct marked order and residual separation require every marked slot >= actual Z, each residual p<Z. If these conditions fail, atom must remain in arithmetic boundary P07 or have separately proved exact representation. Do not assume source membership from coordinate box alone.

For fixed j, Z,D,cap=ceil Z freeze exactly by definitions (not approximation). For fixed rank r, let beta_r(e)=actualSmallRosserPlus N cap w B e if r even, actualSmallRosserMinus N cap w B e otherwise. Use zero off actual small support (actualSmallRosser± already zero there by active-support implication). Let ordered label blocks (i,m_i), disjoint half-open rough prime sets R_i as finePrimeSet. Let M_res=prod_i m_i!. For each residual rank word with distinct primes, its product d has one sorted descending representation; gate checks on sorted vector and original marked Cartesian legality are prerequisites. We seek exact atom coefficient at all q (including zero outside actual support):
rho_atom(q)=((-1)^r/M_res)*1_Squarefree(q)*sum_{word,e: e*prod(word)=q} beta_r(e)*prod_{marked i} f_i(p_i)*prod_{rough i} g_i(p_i).
Here f_i are actual inner box product profiles on marked coordinates, rough g_i are literal label indicators (or identical within each repeated label block); marked weights already factor by whole_atom_fixed_group_profile. External atom scalar/sign if present is restored once. No new weight on original coefficient. This is a weighted pushforward of the actual rho; if smoothing lies on the *prime-product* variable side rather than coefficient side, keep weight there instead; do not transfer across roles without actual identity. Exact formula for clean atoms is conditional on original atom decomposition; arbitrary mask remains P07.

| ID | Direct inputs | Single output / derivation |
|---|---|---|
| P09.T12.C01 | t in same original owner cell j, definitions selectedPolicy/ownerBox/rowZ/rowD | Z,D and ceil Z equal fixed row values for every t (rewrite owner_eq_of_mem); no native-to-presieved identification |
| P09.T12.C02 | C01, rowSupport/rowCoefficient definitions | all actual presieved rowSupport/rowCoefficient use identical cap,w,Z,D,B on this atom, including W |
| P09.T12.C03 | fixed rough label universe, disjoint half-open ordered labels, squarefree d word | within-label sorting preserves membership and yields unique descending ps; each p in roughPrimeUniverse |
| P09.T12.C04 | C03, literal upper endpoints satisfy strict total and even-index cube tests, nonnegative coefficients | sorted ps satisfies ordinaryRosserPrefixAdmissible false D ps.reverse via original_upper_prefix_iff_log; verify exact library symbol/argument order from fine-box module |
| P09.T12.C05 | C03, distinct prime word, d=ps.prod, all p in roughPrimeUniverse | d divides roughPrimeUniverse.prod by selecting distinct prime factors (unit included) |
| P09.T12.C06 | C04, C05, ordinaryRosserPrefixAdmissible definition | d<D and UpperAdmissibleSet D d.primeFactors (primeFactors equals ps.toFinset) |
| P09.T12.C07 | C05–06, D>1, mem_ordinaryRosserRetainedModuli_iff false D, sorted prime carrier | d in firstExitRetainedModuli (ordinaryRosserRetainedPolicy false D) roughPrimeUniverse |
| P09.T12.C08 | C07, ordinaryParityRosserRetainedModuli_eq false, fixedRoughSupport_eq_firstExitRetainedModuli_of_even_retained, ordinaryRetainOdd definition | d in actual fixedRoughSupport; reverse inclusion needed for exact relaxed Cartesian identity, NOT merely support upper bound |
| P09.T12.C09 | C08, ps sorted distinct same product, canonicalSlots_prod/descending/nodup, prime factorization uniqueness | ps=canonicalSlots; length r |
| P09.T12.C10 | C09, roughWeight_eq_slot_sign with D>1 | roughWeight(d)=(-1)^r |
| P09.T12.C11 | C10, commonSmallWeight definition | commonSmallWeight(d,e)=beta_r(e) exactly: parity of r determines sign; no d-dependent small level |
| P09.T12.C12 | C08,C10–11, e in actualSmallRosserSupport, presieved_coefficient_value | rowCoefficient(t,e*d)=(-1)^r*beta_r(e) on either branch |
| P09.T12.C13 | C12, actual rowCoefficient_abs_le_one, \|(-1)^r\|=1 | \|beta_r(e)\|<=1 for all e in actual small support when at least one legal d and t exists; use anchor d,t; if no active anchor, exact atom is zero; outside support beta_r=0 by active_small_beta_data |
| P09.T12.C14 | beta_r(e)!=0, active_small_beta_data, actual small support | e>0, e<N^ell, small-prime supported and squarefree (divisor of squarefree actual small prime product; inspect exact support lemma), coprime N |
| P09.T12.C15 | C14, marked slots>=Z>=w, rough slots>=w | small primes disjoint from all marked/rough slots. For a product q, e uniquely determined by all prime powers below w; same for group3 small attachment after rough relaxation |
| P09.T12.C16 | marked slots fixed disjoint ordered intervals, every marked p>=Z and rough p<Z, e<w-prime-supported | every squarefree product word determines marked tuple uniquely and rough d via upper/lower prime supports (or use joint_modulus_injective once membership C08,C12 established) |
| P09.T12.C17 | C03,C09,C16, equal rough slot profile within each label block | exactly M_res permutations for each original descending residual word, weights equal; actualPrimeLabelBlocks_moebius_fibre_normalized candidate reuse on squarefree fibres |
| P09.T12.C18 | C17, C12, product weight factorization, original mark pushforward, literal termwise mask legality | dividing by M_res recovers original signed weighted coefficient on each squarefree q, including q with no represented word (empty fibre zero); global squarefree indicator retained on BOTH count and mean |
| P09.T12.C19 | C18, actual rho squarefree support from actual_joint_arithmetic_support | extend equality to every nonsquarefree q by zero on both sides; q=0 excluded by positive factors |
| P09.T12.C20 | fixed anchor group map, local labelled slot profiles with norm<=1, group product fibre | absolute group coefficient <=product of within-group label factorials M_g: product fibre determined by prime multiplicities, disjoint supports, number per label <=m_label!; marked factors distinct labels, no marked factorial |
| P09.T12.C21 | C20, M_g>0 | normalized gamma_g=C_g/M_g one-bounded, including units, zero unsupported |
| P09.T12.C22 | C15,C21, beta_r one-bounded | beta_r*gamma_2 (Dirichlet convolution) one-bounded because each product has at most one small/rough split; no squarefree assumption needed here |
| P09.T12.C23 | C20–22, product fibre splits along disjoint group indices, original M_res | exact three-factor convolution multiplied by (-1)^r*prod M_g/M_res and global Squarefree indicator. Marked product profiles retained. No double normalization |
| P09.T12.C24 | C23, every nonzero local prime p coprime N, actual small support coprime N | each group coefficient support individually coprime N, not inferred by signed cancellation |
| P09.T12.C25 | C23–24, C15, p>=w for marked/rough, beta squarefree, relaxed support from G24.S05/P07 | dropping global squarefree adds only p^2 collisions for p>=w (possibly repeated across groups), collision remainder exactly previous P09.T17–23 |
| P09.T12.C26 | C25, exact modulus scale bounds, A24 half-open dyadic ownership | after paying collision once, sum of normalized dyadic triple convolutions for PP; same sign/scalar restored for both progression and coprime mean |

C04 is a precise source-to-gates bridge, not proof that all atoms are clean. C13 uses existing row bound with anchor d and all e, so no separate beta norm theorem needed. T12.C18 still requires literal exact decomposition/ownership of actual atoms; arbitrary residual cube crossings and sharp marked masks cannot be ignored. C20 requires disjoint alphabet within each group; if smooth support overlaps, either retain literal label ownership or prove weighted identity, do not use disjoint-support count on overlapping labels. C14 and C05/C06 require exact pinned support declarations, not assumed Mathlib names.

## 5. Design delta and next indispensable unresolved root

G24 witness issue reduced to minimal e-divisibility and original mark/split provenance adapter; exact ordinary and W constructor definitions read. Parameter long-branch numeric inequalities paid mathematically using actual selected-bank bound; no smaller fake zeta. Fixed-rank common beta choice and mesh quantifier order specified, using existing ALL16 density proof and arbitrary epsilonMax. T12 converse from upper gates to literal retained support and clean Cartesian signed coefficient now has complete mathematical argument conditional on actual atom legality/symmetry.

Remaining hard blocker: prove actual global coefficient domain decomposes into such clean Cartesian atoms plus arithmetic boundary error whose progression AND mean are paid without circular use of sharp PP. This is P07.B16/B17 or independently valid positive boundary route B40/B43 and actual consumer. Also P10.1 actual prime AP vs product error identity, P15.M14 true shared B analytic estimate, H248 count/actual density, n48 witness bytes and F086 terminal R/D/F. Exact Lean declaration type and receipt audit still open on the newly expanded subchains. No code/compilation; no new accepted proof. Original F086 closures 0; S1 F086 closure 0. DESIGN_OPEN / NOT READY; construction locked.
