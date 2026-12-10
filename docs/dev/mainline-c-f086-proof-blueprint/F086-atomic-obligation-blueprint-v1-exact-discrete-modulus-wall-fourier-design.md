# F086 v1 — exact discrete modulus-side wall separation (design only)

Baseline c3511ed0c77c3eda2fbb71e86483f571e40dd4dc. S1 b=3/4; preserve frozen F086, actual ALL16 jointPresievedSigma, same common beta, fixed owner and all 1,190,700 rows. No Lean construction or new compilation. This is an alternative to P07.B16/B17 (signed sharp residual) and B40/B43 (positive boundary route) for the **modulus-side** gates only. It is not a new external theorem, not a proof of M, not an arbitrary mask result and not an assertion that the entire blueprint is frozen. The original PP statement has fixed atom count/scalar norm; do NOT call that statement on the new growing family. Instead use the original local M directly and pay its arbitrary logarithmic saving against the exact finite Fourier L1 norm. This is an internal alternative decomposition of the same arithmetic sum. Retain original smooth Fourier and SW for HB/product variables.

## 1. Exact gate separation lemma (mathematical derivation)

Fix integers d>=0, a_i in Z, A=sum_i |a_i|, integer C>=1 and N>=2; each positive integer slot v_i<=N^C. Let S(v)=sum_i a_i log(v_i). Want 1_{S(v)<b} or 1_{S(v)<=b}, for an arbitrary real b (possibly depending on N and the fixed owner). No rationality of b is necessary. Rational linear coefficients in log coordinates can be cleared by one positive integer denominator and log N>0. Define P=prod_{a_i>0} v_i^{a_i}, Q=prod_{a_i<0} v_i^{-a_i}. Then S=log(P/Q), P,Q<=N^{CA}. For distinct S values, with P/Q<P'/Q', the integers P'Q>P Q' are separated by at least one, and
S'-S = log(P'Q/(PQ')) >= log(1+N^{-2CA}) >= 1/(N^{2CA}+1).
The last inequality follows from log(1+t)>=t/(1+t) (integrate 1/(1+s) over [0,t], or derivative). A=0 is constant. This includes exact equalities and endpoints, independent of how close b is to a slot value.

Take L=8(A+1)N^{2CA} (natural), u_i(v_i)=floor(L log v_i) (integer), s(v)=sum_i a_i u_i(v_i). Then |s-L S|<=A, while any distinct S values differ after scaling by >=4(A+1)>2A. Consequently every pass tuple has s strictly below every fail tuple, for either strict or weak original gate; equal S values all receive the same pass/fail label. If pass set is empty or full use constants. Otherwise set t=max_{pass} s, on the finite Cartesian carrier. Then gate iff s<=t. This is a proof choice on finite sets, not an algorithm enumerating N-sized tuples during Lean construction.

Take B=ceil(L C A log N)+A+1, M=2B+1. Then |s|<=B, t in [-B,B], y=s+B in [0,M-1], no wrap. Let H(y)=1_{0<=y<=t+B} on Z/MZ, e_M(z)=exp(2 pi i z/M). Normalized Fourier coefficient c_k=(1/M) sum_{y=0}^{t+B} e_M(-ky). Orthogonality gives
H(s+B)=sum_{k=0}^{M-1} c_k e_M(kB) prod_i e_M(k a_i u_i(v_i)).
Each slot factor is unit modulus. For k=0, |c_0|<=1. For 1<=k<M, write j=min(k,M-k). Geometric series, |1-e_M(-k)|=2 sin(pi j/M)>=4j/M, numerator <=2, hence |c_k|<=1/(2j). Sum <=1+sum_{j=1}^{floor(M/2)}1/j<=2+log M. M<=C' N^{2CA+1} for N>=2 with C' fixed by A,C; so sum |c_k|=O_{A,C}(log N). All constants fixed before N, b, carrier and frequency. No derivative or approximate cutoff, no requirement that b stay away from integers.

For J fixed mixed gates multiply exact expansions (and constants); coefficient L1 <=product of individual L1, O(log^J N). Complement of a gate uses the opposite inequality or 1-H; union via inclusion-exclusion or known disjoint split. For a fixed Boolean circuit one obtains a fixed sum of products of indicators and complements with total Fourier L1 <=C log^J N for some fixed J. This permits rational affine order, prefix sum, cube, row, mask gates and constant rows. It does NOT license arbitrary non-affine arithmetic predicates. The frequencies can be polynomial in N; they must never be put into the HB alpha or beta as smooth Mellin frequencies.

## 2. Atomic finite Fourier obligations

| ID | Direct inputs | Single output and derivation |
|---|---|---|
| P07.X01 | positive integer slots <=N^C, fixed signed integers a_i | define positive P,Q by splitting signed exponents, each <=N^(CA) by product bounds |
| P07.X02 | X01, log of products/powers | S=log P-log Q=log(P/Q) |
| P07.X03 | X01-02, S<S' | positive natural P'Q-PQ'>=1 by cross multiplication |
| P07.X04 | X03, PQ'<=N^(2CA) | S'-S>=log(1+N^(-2CA)) by monotonic log |
| P07.X05 | t>=0 | log(1+t)>=t/(1+t) by integrating 1/(1+s)>=1/(1+t) on [0,t]; alternatively derivative nonnegative and value zero |
| P07.X06 | X04-05, N>=2 | S'-S>=1/(N^(2CA)+1) |
| P07.X07 | L=8(A+1)N^(2CA), floor inequalities | absolute rounded-sum error <=A by finite triangle |
| P07.X08 | X06-07 | if S<S', then s<s' since L gap>2A |
| P07.X09 | pass gate strict or weak, fail, X08 | every pass s<every fail s; equal S never split |
| P07.X10 | X09, nonempty pass and fail, finite carriers | max pass t, gate iff s<=t; empty/full exact constant branch |
| P07.X11 | X07, log v_i<=C log N | absolute s<=B with B=ceil(LCA log N)+A+1 |
| P07.X12 | X10-11, M=2B+1 | shifted s+B lies in 0..M-1, interval 0..t+B owns exact gate |
| P07.X13 | X12, ZMod standard character orthogonality | finite normalized inverse DFT of interval H, including k=0 |
| P07.X14 | X13, additive character multiplicativity on ZMod | separate constant e_M(kB) and slot phases e_M(k a_i u_i) |
| P07.X15 | X14, real exponential phase | each slot phase norm=1, including negative a_i |
| P07.X16 | X13 | zero coefficient=(t+B+1)/M, norm<=1 |
| P07.X17 | nonzero k mod M | finite geometric series numerator 1-e_M(-k(t+B+1)), denominator nonzero 1-e_M(-k) |
| P07.X18 | j=min(k,M-k), 0<j<=M/2 | denominator norm=2 sin(pi j/M), >=4j/M via sin concavity chord on [0,pi/2] |
| P07.X19 | X17-18, numerator norm<=2 | coefficient norm<=1/(2j) |
| P07.X20 | X16, X19, at most two k per j | sum norm<=1+harmonic(floor(M/2))<=2+log M by integral comparison |
| P07.X21 | X11, L formula, log N<=N | M<=C' N^(2CA+1), fixed C'>0; log M<=C'' log N for N>=2 |
| P07.X22 | X14-15,X20-21 | exact one-gate unit phase expansion with O(log N) restoring L1, uniform in cutoff |
| P07.X23 | rational coefficients r_i, log N>0 | clear fixed positive denominators, rescale threshold by log N; apply X22; zero coefficient row constant |
| P07.X24 | J fixed gate expansions | multiply finite sums, use product of L1 sums, preserve slot factors norm<=1 |
| P07.X25 | fixed circuit, X24 | complements/opposite gates, disjoint unions or inclusion-exclusion give exact fixed sum with O(log^J N) L1; explicit circuit required |

Reuse scan: Part3ActualCommonIntervalCompletion.lean contains finiteFourierCoeff_eq_sum, cyclicIndicator_inversion, cyclicCharacter_eq_exp using ZMod; extract/reuse its underlying Mathlib orthogonality, not its PacketData assumptions or a claimed L1 estimate. X17-X21 require actual exact theorem signatures and receipts. No imported estimate beyond elementary log/sin/finite geometric identities. X01-X25 are mathematical proof instructions; not accepted Lean nodes.

## 3. Literal ALL16 binding and grouped coefficient

Read source:
- CurrentChenUpsilon1011JointOverlapFiniteMean.lean c463a24e57d01724d0f25de449c7042e599d21a5: jointSelector, joint_carrier_order, joint_band_and_mask, jointSelector_eq_original_union. Native slots ascending p1<p2<p3<p4; logarithmic coordinates reverse order. Required tests p1>=N^(417/5000), p3<N^(19/125), p4<N^(59/250), AND (p4<N^(19/125) OR not E(p3,p4)). Thus low band has no E. Do not incorrectly remove paired rows from low band.
- P5ZU1011OriginalSixteenJointNativeCompiler.lean 67d27e1672ed982039e72924ded70f8f1a100748: ordinaryTuples=jointSelector filtered tupleTag!=0; exact_cell_reindex; selectedCellTuples_geometry and static. At fixed owner j the tag/policy is constant. No need to re-derive dynamic minimum comparison inside each arithmetic term. P5ZU1011OriginalFifteenNativeGridCells.lean ce5833bee7b3497e2b4ed90c3314d1f1c6681feb unique_cell and cast_grid_lo/hi; original owner faces half-open.
- P5ZU1011OriginalPairedRowPrimeTests.lean d2d2237838e7d6baaeffee5352ca99b9f45b0347 rowGates, rowRegion_eq_mixed, rowRegions_unique_owner, nativeMask_actual_adopted. E=False and actual fixed finite paired rectangle masks only. If E=arbitrary predicate in an intermediate API, keep that API conditional; audit every real root consumer before claiming coverage.
- P5ZU1011OriginalSixteenPolicyBank.lean 3e67c9db892ceec534fead2bbd60e8116b5718a4 capLinear, capOffset, selected/fullSquareLinear; P5ZU1011OriginalSixteenEligibilityState.lean 019e4b00145cc0a7a0ff82ac5e076cd78d4f97f2 testLinear, MixedGate.Holds; P5ZU1011OriginalSixteenCommonStatePrimeTest.lean ab6b7c7858de0cbab925fa48ec0a8161df8e2ee4 originalGates. Rational left coefficients; if a consumer truly needs the 247-state circuit apply X23 to each literal enabled row. Ordinary static owner requires only direct source/owner tests.
- P5PresievedRoughSlotAffineGates.lean 1514601755048c8a2c0f8a3a22308409a5c55c30 original_upper_iff_indexed, original_upper_prefix_iff_log: strict descending and total/cube at even zero-based indices. On the full Cartesian box impose explicit strict order for each adjacent rough slot, even when their interval labels coincide. Do not quotient by permutations then attach nonsymmetric phases.
- P5OriginalJointPresievedCompiler.lean 33d6ed92c8b17a916a8bd5da97622cc6ce6f7f59 joint_exact_pushforward, joint_modulus_injective, jointSigma_eq_row. P5OriginalOrdinaryCommonBetaModel.lean 062a935a81b24f3a5c92cebc38147c2057f5d6a6 presieved_coefficient_value, commonSmallWeight; canonical signed rough rank and unique beta/rough split. For rank r the sign (-1)^r and beta_r fixed per original owner and rank, not by factor values. Beta remains supported below w, e<N^ell, coefficient norm<=1. Retain beta support and coprimality.
- P5OriginalAllSixteenPresievedEndpointGates.lean 49d3601aa9112896c2c1832bd80bb1f08d1bac1f, actual_all16_reserved_factors and exists_actual_all16_endpoint_medium_threshold. Use previous same-witness and anchor fixed group design, not a fresh assignment for each q. Need export same e|c and actual slot provenance from existing proof as described there.
- ActualFrozenSlotCoefficientRegrouping.lean d353f59d377d98d9f6ba2ffe35bb4d3878aee94a actualPrimeSlotBox, actualPrimeTuple_threeGroup_sum_normalized, actualPrimeSlotBox_normalized_abs_le_one. Current normalized identities unweighted; the phase-weighted version follows by finite tuple permutation/product regrouping and cardinal bound. No assumption of symmetric phases.

Choose fixed fine half-open labels for all prefix/rough slots, small enough for prior endpoint budget ell+(4+r)mesh<=tau, uniform bounded r. Freeze each owner before N; for each actual nonempty box and medium length select one actual active full witness. A choice is allowed to depend on N, owner, box and U, not on q within the resulting sum, not on error sign, and not on Fourier frequencies. Empty actual boxes contribute zero and need no licence. Relax to the full product of fixed single-slot prime carriers (prime, target exclusion, actual cutoff, label); enforce all original coupled gates exactly by X25. This gives the original sum for every test of q, not merely for AP. Each slot occurs in the word in original position, and strict order makes each retained word unique. Therefore no original rough repeated-label factorial is necessary in this ordered representation; do not retain the earlier 1/M_res as well. For each Fourier term group using the anchor groups. For g with m_g prime slots define gamma_g(v)=(1/m_g!) sum over ordered group tuples of product of the unit phases with product v. Norm<=1 since at most m_g! ordered prime tuples with a fixed product (including repeated primes); for m_g=0 this is delta_1. Restore the three m_g! once. Group3 absorbs beta by unique split of primes <w versus >=w (including relaxed repeated primes). This gives exact coefficient norm<=1, positivity of carriers and target coprimality. The original strict order gates plus disjoint prefix/rough/small cutoff ensure global squarefree on the EXACT sum. Expanded summands may include repeated primes; if actual M proof requires squarefree pairwise group support rather than literal MediumAdmissible (which only asks coprime target), pay the already designed collision remainder with the additional fixed polylog L1 loss. Do not assume missing analytic premises.

| ID | Direct inputs | Single output and derivation |
|---|---|---|
| P07.X26 | actual jointSelector filter, slots coordinate reversal | original ordered support is single-slot carriers times six order/band gates and exact low/high mask Boolean |
| P07.X27 | X26, nativeMask_actual_adopted, row uniqueness | exact high-band exclusion =1-sum paired row indicators; low-band independent of mask; E=False is constant |
| P07.X28 | selectedCellTuples_geometry/static, unique_cell | fixed original owner and policy/tag, exact half-open cell faces, no duplicate row |
| P07.X29 | original_upper_iff_indexed, strict descending, fixed frozen D,Z | retained rough support equivalent to explicit order, total and cube gates plus fixed prime carrier (including rank zero) |
| P07.X30 | X26-29, common beta split and signed slot value | original mark sum equals sum on ordered relaxed rectangular carriers multiplied by exact gate indicator and (-1)^r beta_r(e); prove both directions via unique mark and sorted slots |
| P07.X31 | bounded rank, previous fixed mesh and same-witness e|c | choose anchor in nonzero box, freeze group indices; all relaxed products and dyadic lengths <=same endpoints, four M gates and complete cap from prior design |
| P07.X32 | X30, X23-25 | exact expansion of ALL16 modulus coefficient on that box for arbitrary test F(q), with O(log^J N) restoring L1 and unchanged beta |
| P07.X33 | X32, fixed group indices | product of separated phases reorders by fixed slot permutation, no symmetry assumption |
| P07.X34 | X33, prime factorization uniqueness, finite tuple count<=m_g! | each normalized group coefficient has norm<=1, including empty groups and repeated prime occurrences |
| P07.X35 | X34, beta norm<=1 and unique split at w | attach beta to group3 with norm<=1, positive supported product, target coprime; other groups unchanged |
| P07.X36 | X33-35, finite sum by product and restore factorials | exact threefold product convolution for each frequency, restore each factorial once, no extra repeat-label normalization |
| P07.X37 | X31,X36, disjoint dyadic lower length ownership | all emitted three-factor atoms satisfy original numerical gates independent of frequency; gamma supported in factorCarrier and coprime N |
| P07.X38 | X32-37, conditional collision requirement | either use literal M coefficient class as is or remove repeated primes with previously designed collision power bound times polylog L1; record exact M hypothesis before choosing |
| P07.X39 | actual HB alpha SW and beta fixed divisor bound, X37, M uniform for complex gamma | apply M with target exponent A+J+fixed chart/normalization losses, unaffected alpha frequency, sum via L1 not cardinality |
| P07.X40 | no-medium HB chart, original complete cap, actual abs rho<=1, original Brun E4/E5 | retain original sharp modulus coefficient directly; long estimates already pointwise q with weighted sum and need no wall separation |
| P07.X41 | X39-40, exact original prime/HB discrepancy identities, trim/power/centre errors | recover same jointAP bound for actual finite masks only, conditional on those remaining suppliers; no separate P07 boundary term |
| P07.X42 | X41 plus previous P16 actual terminal and density, fallback and numerical suppliers | replace sharp P07 residual route only after exact consumer matching; do not alter F086 or count/mean rho |

## 4. Quantifier and scope audit

The finite Fourier index count grows polynomially, violating the literal *fixed* PP compiler premise if passed as a black box. X39 instead uses Part3DistributionTargets.lean MediumAtom / MediumAdmissible / UniformAuxiliarySW / RestrictedMediumObligation at a family indexed also by N, boxes and frequencies, with common coefficient norms, same residue/scale and same SW alpha. Its final constant precedes all these indices. Then for each N sum |c| times uniform bound. Original PP proof section 3(T), section 5, section 6–10 can be used at their local analytic boundary, with extra logarithmic exponent. This is not a claim that the original fixed-count PP interface is already satisfied. HB/product-side masks cannot use this method without proving uniform high-frequency SW and long profile estimates; the actual fallback rankWeight is on the product side, so this does not solve the fallback cap/partition obstruction. Nor does it prove the shared B spectral M root or actual H248 count.

X31 exact same-witness and complete support are still uncompiled designs; X30 actual reverse carrier dictionary must be type-pinned. X39 real M remains open; the previous source explicitly states the estimate missing. X40 uses only original coefficient magnitude and original long budgets, not a new estimate. Do not infer entire F086 closed. Do not run Lean before all remaining math obligations frozen. Remaining: exact F086 terminal DAG, fallback same-Q/rho signed product and density licensing, n48 certificate, H248 actual count/feedback, M14, original HB chart profile derivatives/SW, actual terminal R/D/F. Status DESIGN_OPEN / construction LOCKED. New accepted Lean nodes 0.
