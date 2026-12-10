# F086 v1 — P08/P09 whole-box factor compiler, P13 Fourier-tail design
Baseline a5ff66c2656f95d57131f72aa327e2d67e9eccb5. Design only; no Lean changes or compilation. Existing P08/P09/P13 IDs retained. Suffixes below are finer candidate assertions, not proven or frozen nodes. Original source: distribution-prime-product-completion-20261010.txt, frozen paper b09e5791235ea2249ebc100db9d728251b276efa, §§1,3,4. Preserve actual ALL16 common-beta coefficient and original F086 target.

## 1. Supplier identity and the genuine missing join
Source blobs read at baseline:
- ActualTwoCapacityGreedy 69b09183694b442d3bcad9d615dc99f939b94d03: actualTwoCapacityGreedy_correct(weight,A,B,input,hA,hB,hfull) returns BoxPartition and both capacity inequalities.
- ActualSelectedPairFactorization 609f3007f927794bf717d2e52031dc40581ab2c0: actualSelectedPairFactors with C≥1 selected-complement branch, C<1 full-vector repair; tuplewise, not whole-box.
- ActualFrozenSelectedPairAssignment f7ad705e260ea6753020733590b36fcfab2cc3d9: assignment_fibres, assignment_card, uniform_card, sum_partition. Nat upper endpoints; actual real endpoints require directed conversion with reserves.
- P5PresievedRoughEndpointAllocation 1aeb5465aa4cb47a91621f4c2c8381690407ca1d: endpoints_original_admissible, endpoints_original_dwell, endpointGroups_capacity, endpointGroups_all_tuples. Ordinary residual upper cube gates with even zero-index, not arbitrary full marked selected/W gates.
- P5PresievedFineLabelPrimeBoxes 295bfe8b96e33183e1b3daab465cd9dfbeafb706: fine_box_log_dictionary, finePrimeSet_disjoint, original_upper_on_fine_box, fixed_group_product, fixed_group_length. original_upper_on_fine_box requires strict separation of every ordered slot; tied labels are not covered.
- P5OriginalAllSixteenPresievedEndpointGates 49d3601aa9112896c2c1832bd80bb1f08d1bac1f: exists_actual_all16_endpoint_medium_threshold. For each active q there EXISTS (a,b,c) with abc=q and any Q_i between a_i and 2 N^tau a_i satisfies NumericGates. It does not assert every factorization has the gates.
- P5PresievedFixedGroupBetaEndpointRatios 4e624bea908ffc5617f7e190540cbc29b5f5cb1a: actual_fixed_group_endpoint_ratios; exists_actual_coefficient_fixed_box_length_threshold explicitly needs fixed group encoding of constructor. Honest beta/mesh budget ell+(4+r)*mesh≤tau, ell=nu0*epsilon, tau=zeta/1000.
- P5OriginalJointPresievedWFactors 6c60b2f5ff352ecff5b1f305c9612323973cf869: active_joint_W_mark_factors, distinct W case, exact active q; no automatic endpoint group map.
- P5OriginalPresievedRoughPrimeSlots 372f8d4fe33135f96ee899654d11131e903a5c1e: canonicalSlots_prime_data/prod/length/original_upper_gates.
- P5OriginalPresievedRoughSlotCoefficient fe5a10c469ed6fcd15654c1d887af3a8fa6e76bb: ranked_product_unique, roughWeight_eq_signedSlotCoefficient, presieved_row_eq_signed_slots.
- ActualPrimeMultiLabelNormalization 7525ac4b9d4e794c234167486a39f9380d71fa35: actualPrimeLabelBlocks_moebius_fibre_normalized preserves global Möbius and factorial, not general unrestricted convolution bound.
- P5RoughLogGridSmoothTensorPartition 571554f3290da0559569b95caba6db5f026f50aa: primeTensor_separated, primeTensor_subpartition, exists_all_tensor_derivative_budget. Smooth supports can overlap; cannot count them as disjoint labels in unrestricted convolution.
All source-only status preserved. Exact source hash/current object/axiom closure required before reuse as accepted.

## 2. P08 fixed allocation: each output and required premises
Let T=N, n/eta owner mesh fixed, w=N^(nu0 epsilon²), B=N^(nu0 epsilon), ell_beta=nu0 epsilon. r residual rank bounded before N, four marked prefix slots distinct; actual q=prefix*e*d. Fine log boxes [l_i,u_i) keep original target exclusion and w≤p<Z. For marked vector define endpoint weights t_i=N^u_i. Auxiliary level D may exceed physical density cap only per original C0; no substitution into rho/density. Medium U fixed by local chart, A=U x^-zeta (actual source version must match).
|ID|Direct inputs|Output and derivation|
|---|---|---|
|P08.G01|actual jointPresievedSigma nonzero, joint mark support and injectivity|extract unique original t,r; q=fullPrefix(t)*r|
|P08.G02|G01, original small/rough split, w≤Z|r=e*d with e small,d rough, exact beta, both positive; uniqueness|
|P08.G03|G02, canonicalSlots_prod/length, actual support rankBound|d=product of descending residual slots, r_slots≤R; no padding prime or omission of unit|
|P08.G04|G03, four marked coordinates and residual label owner|ordered complete slot list has length 4+r_slots and fixed labelled occurrence map|
|P08.G05|fixed disjoint alphabet, actual log box dictionary|each slot p_i in literal [N^l_i,N^u_i); same target/cutoff exclusions|
|P08.G06|G05, source physical full and selected gates, whole box|upper endpoints satisfy every original full/selected square inequality with positive reserve; derive actual coefficients of affine form and bound by endpoint errors|
|P08.G07|residual upper cube gates at u_i, Antitone u, u_i≥0|endpoints_original_admissible; only ordinary residual vector, not full marked vector|
|P08.G08|G07|PrefixSquareBound at endpoint weights via endpoints_original_dwell|
|P08.G09|1≤A≤D, D>0|Bcap=D/A≥1, A*Bcap=D; distinguish Bcap from physical beta B|
|P08.G10|G08,G09, actual full-vector hfull|endpointGroups_capacity for ordinary two-capacity case, deterministic prefer-left; explicit full/selected support still required for combined vector|
|P08.G11|actual selected branch, selected index pair, endpoint exponent sums|b0=selected endpoint product; actual tent lower and both upper bounds (P08.1–3) separately|
|P08.G12|G11, A>0,b0>0,D>0|C=D/(A*b0); split 1≤C or C<1|
|P08.G13|G12,C≥1, selected complement PrefixSquareBound at A*C, A≥1|fixed complement partition via actualTwoCapacityGreedy_correct, middle group selected pair|
|P08.G14|G12,C<1, full PrefixSquareBound at D, D/A≥1|full-vector two-capacity repair, third group empty, D/A<b0|
|P08.G15|actual W policy and first two marked slots, original W capacities|W initial two groups and third capacity, exact W source inequalities; cannot replace W by selected-pair repair|
|P08.G16|G15, original first failure condition and next endpoint≤third slot cap|W first-failure transition; capacity for transferred group; actual first-failure index fixed on endpoint vector|
|P08.G17|G16, remaining full square tests|W tail allocation via original greedy invariant; empty tail handled explicitly|
|P08.G18|G10/G13/G14/G17, complete original distinct slot index list|each index in exactly one of 3 groups; assignment fibres and exact permutation proof|
|P08.G19|G18, actual natural tuple beneath same upper endpoints|product of actual groups equals actual q/e; multiply beta in third group once|
|P08.G20|G18, endpoint capacities, positive slot values|each group product≤product of its endpoint weights; no group changes with tuple|
|P08.G21|G20, all widths≤mesh, 1≤e≤N^ell_beta|actual factor≤F_g≤N^(ell_beta+(4+r_slots)mesh)*actual factor; F_g includes beta endpoint only group3|
|P08.G22|G21, choose ell_beta+(4+R)*mesh≤tau|F_g≤N^tau*actual factor for all groups. Need reserve epsilon chosen small enough; epsilonBudget alone must be checked|
|P08.G23|G22, fixed endpoint exponent inflation, actual original monomial reserve|derive strict gates for F_g. Increases in exponents on Q_i sum to (1,3,8,8) for 4 gates; actual factor witness compatibility below|
|P08.G24|G19–23, same original constructor witness|identify fixed-group product with the actual licensed witness (a,b,c), or prove endpoint allocation monomials directly from original capacities. OPEN: existence of an admissible triple is not this identity|
|P08.G25|G24, actual factor support, dyadic partition|for each group choose unique half-open dyadic interval [2^j,2^(j+1)) containing actual group value (including 1). Define Q_i=2^j, not F_i|
|P08.G26|G25, all factors in their dyadic interval, Q_i≤actual factor≤F_i|NumericGates at Q_i follow from gates at F_i by positive exponents; factorCarrier contains group. Endpoint theorem's Q_i≥a_i is only an upper-envelope stage, not the final dyadic carrier|
|P08.G27|G18, fixed r≤R|≤3^(4+R) group words; partition finite atom sum by words, preserves signs and fixed restoring scalars|
|P08.G28|G25, q≤N^Theta, each group positive|O((1+log N)^3) dyadic triples; exact boundary owner restriction, no repeated endpoints|
G06, G11, G15–17, G23–24 are not primitive yet: full selected/W source edge must be expanded and bound. No claim P08 complete. Do not use pointwise factorization as proof of a fixed convolution.

## 3. P09 exact coefficient tensor and global collision
Fix one original whole atom, exact disjoint label alphabet I, m_I occurrences. A complete prime word may have repeats only in relaxed coefficient used for error. For each group j, m_{I,j} counts label occurrences; M_j=prod_I m_{I,j}!, M_all=prod_I m_I!. Original marked residual denominator M_res if the marks are distinguished. 
|ID|Direct inputs|Output and derivation|
|---|---|---|
|P09.T01|G04,G05, disjoint label supports, integer n≥1|each prime divisor in valid word has one label, including endpoint ownership|
|P09.T02|T01, product n, prime factorization multiplicities nu_p(n)|for each label sum_{p in I}nu_p(n)=m_I on supported fibre|
|P09.T03|T02, multiset permutations of m_I labelled occurrences|fibre count m_I! / prod_{p in I}nu_p(n)! (finite bijection of sequences)|
|P09.T04|T03, independent labels|unrestricted C(n)=prod_I m_I! / prod_p nu_p(n)! on correct support, zero off it|
|P09.T05|T03 for each group, every factorial≥1|0≤C_j(n)≤M_j on ALL n; n=1 empty word, n=0 no positive prime product|
|P09.T06|T05,M_j>0|gamma_j=C_j/M_j is one-bounded for all n|
|P09.T07|G18, product fibre bijection|unrestricted C=gamma1*gamma2*gamma3 times prod_j M_j, Dirichlet convolution exact|
|P09.T08|T07, M_all>0|C/M_all=(prod_j M_j/M_all)(gamma1*gamma2*gamma3)|
|P09.T09|original marked slot coefficient, M_res, actual sign|correct restoring scalar prod_j M_j/M_res times original marked multiplicity; never divide by M_all and M_res both|
|P09.T10|actual canonical ordered support, all labels distinct or tied label symmetry proven|recover original signed residual coefficient on squarefree words; ActualPrimeLabelBlocks_moebius_fibre_normalized is a source supplier when full product test is invariant|
|P09.T11|smooth labels overlapping, literal owner alphabet and smooth partition|prove weighted fibre equality or keep disjoint exact labels before smooth partition; overlapping weights do NOT satisfy T01 automatically|
|P09.T12|same-label order restrictions (ties) and original square gates|show permutation-invariance on each allowed box or pay arithmetic order wall separately P07; cannot invoke original_upper_on_fine_box without strict hsep|
|P09.T13|G02, small/rough prime universes disjoint|if e*d=e'*d' with admissible small/rough factors, then e=e',d=d' by prime factorization|
|P09.T14|T13, |beta(e)|≤1, |gamma3(d)|≤1|attached gamma3 one-bounded; exactly one nonzero e,d pair per product|
|P09.T15|T13–14, p∤N in every actual slot, beta supported coprime to N|each nonzero group gcd(q_i,N)=1, even after relaxation; no inference from cancellation of full rho|
|P09.T16|T07–15, global squarefree indicator in original rho|exact original tensor identity with global squarefree filter retained. Do not multiply separate group squarefree indicators and discard cross-group collisions|
|P09.T17|relax global squarefree, every rough prime≥N^omega, omega>0|difference supported on q divisible by p² for some such rough p; small/rough collision impossible, beta squarefree needs actual input|
|P09.T18|T17, D≤N^Theta, count q≤D with p²|sum collision q count≤D Σ_{p≥N^omega}p^-2≪D N^-omega (integer floors)|
|P09.T19|T17, harmonic q sum|Σ_collision 1/q≤(1+log D)Σ_{p≥N^omega}p^-2≪N^-omega log N|
|P09.T20|T19, fixed divisor/totient bounds q≤D|Σ_collision 1/phi(q) with fixed divisor weights≪N^-omega+o(1); exact reciprocal totient supplier must include nonsquarefree q|
|P09.T21|actual HB complete product b=O(N), coefficient multiplicity≤N^o(1), progression count≤C N/q+1|collision progression error ≪(N+D)N^-omega+o(1), includes b=N|
|P09.T22|T20, complete mass ≪N^1+o(1)|collision primitive mean ≪N^(1-omega+o(1))|
|P09.T23|T21–22, D≤N^Theta,Theta<1|total collision error power-small, absorbs any fixed log loss|
|P09.T24|G27–28, exact scalars T09, fixed rank and finite atom set|restoring scalar norm fixed before N, dyadic count tracked separately as polylog|
T03, T10–12, T20, T21 actual weighted identity remain open until precise proof edges. Original rank0/unit and marked repeat convention not interchangeable. No approximate convolution equality.

## 4. P13 mixed derivatives, Fourier separation and tail
Original source §4 uses z_j=log(n_j/U_j) and compact cutoff equal one on rectangle. Convention w_hat(ξ)=∫ w(z) exp(-i ξ·z) dz, inversion (2π)^(-m). Mathlib Fourier uses 2π convention; normalize by explicit change of variables, never mix constants.
Existing source P4BSmoothPrimeMixedEulerBudget.lean 93dc9f16c3b77a0bae34f9c364d8d38ed24a2f54 proves derivative envelope for a specific 2-variable four-wall profile, not arbitrary F086 HB dimension. P5RoughLogGridSmoothTensorPartition proves fixed-width derivative bound in dimension r. Part3ShiftedTauFiniteInterval.lean 9049be54d1d2c96805262d16b55c3e81b4cb4e76 supplies shifted_tau_Icc_sum_le under actual moving-residue bound; source-only, check imported Part3ElementaryE1RealEndpoint. DivisorMomentBudget.lean 0ebeac3a0f8a4ca6f608e28e0fbc24b13b1e928a only fourth moment on squarefree q; not general fixed divisor powers on relaxed collision q.

|ID|Direct inputs|Output and derivation|
|---|---|---|
|P13.F01|actual individual HB rectangle z_i∈[0,log2] after scaling, fixed m≤6k*|choose compact smooth cutoff identically1 on rectangle, support in fixed larger rectangle|
|P13.F02|group g product p=prod U_i exp(sum z_i)|log p/log N=(sum log U_i+sum z_i)/log N; derivative linear, higher derivatives zero|
|P13.F03|original fixed smooth gate/label profile at log coordinates, F02|every mixed derivative ≤fixed constant for fixed mesh, width and rank; for varying width need explicit width power|
|P13.F04|actual dyadic ψ(c exp(sum z_i)), ψ compact support in [1/2,2]|each Euler derivative bounded independently c on nonzero derivative support; repeated chain rule, polynomial in argument times ψ derivatives|
|P13.F05|smooth trim η(product/N^(1-kappa0)), transition argument in [1,2]|same derivative bound (constant term outside transition, all positive-order derivatives vanish)|
|P13.F06|actual smooth log factors, positive original primes≥cN^a*|1/log p and normalized log HB factors have fixed polylog mixed bounds; denominators ≥c' log N, derivative via chain rule|
|P13.F07|F01–06, finite product rule to total order 2m|D=Σ_{S⊆[m]}||∂_(2S)w||_1≤C log^K x by uniform pointwise bounds and compact support volume|
|P13.F08|w smooth compact, each coordinate twice IBP, boundary zero|Fourier[(1-∂_j²)w]=(1+ξ_j²)w_hat|
|P13.F09|F08, commute partials, expand prod_j(1-∂_j²)|prod(1+ξ_j²)|w_hat|≤D by integral triangle|
|P13.F10|F09, 1D integral ∫(1+t²)^-1 dt=π, Tonelli nonnegative|∫|w_hat|/(2π)^m≤D/2^m|
|P13.F11|F09–10, actual inversion theorem with convention match|w(z)=(2π)^-m∫w_hat(ξ)exp(iξ·z)dξ|
|P13.F12|F11, z_i=log(n_i/U_i), U_i,n_i>0|phase splits ∏ (n_i/U_i)^(iξ_i); constant U_i^(-iξ_i) norm1; same q-independent atom|
|P13.F13|H>0, F09, complement of [-H,H]^m covered by coordinate tails|sup|w-w_H|≤m D/H (use ∫_|t|>H(1+t²)^-1≤2/H and π for other coordinates)|
|P13.F14|F10–12, finite arithmetic sums and integrable domination|signed finite kernel commutes with Fourier integral; retain exact primitive mean and rho|
|P13.F15|actual b complete product, b≠T, q|b-T when progression nonzero|Σ_q |rho(q)|1_{b≡T mod q}≤tau(|b-T|)^(J+1) times fixed log loss|
|P13.F16|actual HB product coefficient norm≤tau(b)^R log^B x|tail progression for b≠T ≤sup tail * fixed log * Σ tau(b)^R tau(|b-T|)^(J+1)|
|P13.F17|fixed divisor orders R,J, b≤C x, |T|≤x^(1+kappa)|Cauchy mixed moment ≤sqrt(unshifted tau^(2R) sum * shifted tau^(2J+2) sum); actual shifted carrier split by sign, no tau(0)|
|P13.F18|tau powers majorized by fixed generalized divisor fouvryTau K; choose kappa≤1/(2K), kappa≥0| (1+kappa)(1-1/K)≤1-1/(2K) by expansion; shifted endpoint term power-small|
|P13.F19|F17–18, actual unshifted/shifted moment suppliers; if b≤C x not 6x rescale with residue gate rechecked|mixed moment ≪x log^E x, uniform before chart|
|P13.F20|b=T, actual product coefficient≤N^o(1), modulus support≤N^Theta and fixed divisor weights|isolated centre tail ≤sup tail*N^(Theta+o(1)); no use of tau(0) or shift bound|
|P13.F21|actual full product mass≪x log^B x, Σ_q |rho|/phi(q)≪log^C x for actual relaxed coefficient|tail mean ≤sup tail*x log^(B+C) x|
|P13.F22|F07,F13,F16,F19–21|choose H=log^L x with L≥A+K+max(E+B,B+C)+fixed slack; tail≤requested x/log^A x|
|P13.F23|F14, uniform local role bounds for all |ξ_i|≤H, F10|retained integral ≤D/2^m times local error; only L1 norm charged, not H^m|
|P13.F24|F22–23, fixed derivative/divisor orders before N|combine tail and retained error; original smooth signed chart estimate, not sharp coupled domain|
F03–07 exact actual HB profile and derivative suppliers require binding. F08–11 require actual multivariate Mathlib Fourier convention and exact IBP/Fubini theorem; F17–19 shifted moment source and K must be audited, F21 cannot use squarefree fourth-moment theorem after global squarefree relaxation. These are remaining containers not READY. P07 arithmetic wall remains separate.

## 5. Freeze audit
New critical joins: G24 (fixed group matches licensed constructor or direct whole-box monomial proof), T11/T12 (disjoint alphabet vs smooth overlap/order walls), F07/F08–11/F19/F21 (actual mixed derivatives/transform/shifted and nonsquarefree moments). All must be actual proved input or expanded further. A14 true shared spectral root, P07 sharp boundary, E09/E10, n48 witness bytes and actual D/F/R edges remain open. No construction before full exact-type proof DAG, all direct inputs, transitive dependency and receipt audit. Current NOT FROZEN / NOT READY.
