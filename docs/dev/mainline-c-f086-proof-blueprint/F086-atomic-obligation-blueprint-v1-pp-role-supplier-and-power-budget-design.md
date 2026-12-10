# F086 v1 — P12–P16 actual PP role compiler and shared analytic input audit
Baseline d23f9cc89e6161d0c4cf66bd3dadb1da32cd88d0. Design only. Preserve all existing IDs, locked F086 and both actual signed errors; no Lean changes, no compilation, no new hypotheses promoted to proof. New suffixes below expand containers, not accepted proof counts.
Frozen proof source: chen-imbalanced-semiprimes b09e5791235ea2249ebc100db9d728251b276efa, proof-library/source/distribution-prime-product-completion-20261010.txt blob 5e59d2881181b29446e5786584d6442e7a96fe04, §§1–10. Scope: fixed smooth geometric marked W, no arbitrary additional arithmetic filters, same rho and primitive mean, fixed finite atom scalar norm. The sharp coupled-domain gap P07 remains separate.

## 0. Real declarations and exact target signatures
- Part3DistributionTargets.lean 178e0fa5acc4f1c5b77b1ff0a3d6b933c9ef3fe6: MediumAtom, MediumAdmissible, UniformAuxiliarySW, RestrictedMediumObligation, RestrictedMediumTarget, primeProductSignedError, UniformPrimeProductTarget. These are *definitions of obligations*, not proofs. 
- Part3PrimeProductChartTransfer.lean e145515a31738ffac7aa2f50aa27fd36c54af287: primeProductSignedError_eq_fibreError, primeProductSignedError_eq_sum_chartErrors, finiteProductSignedError_norm_le_residual, oneLongSignedError_eq_fibreError, twoLongSignedError_eq_fibreError. Each transfer requires exact complete-product coefficient mass identity; not merely support equality.
- Part3LongSlotBrunNormalization.lean 2d1d714b14042cd675db54e7b06a5fff5aeadbba: eventually_longSlot_brunRough_logAccuracy, unweighted sharp long interval, full type below; not a general complex smooth-weight theorem.
- Part3TwoLongRoughSigned.lean e1ebe2d5fa05e890c04ec3ef3a90220e302f58a1: twoLongJointSignedError_rough_sub_upper_norm_le, sum_twoLongJointGapError_smooth_le; bounds rough-vs-Brun transfer, not entire PP.
- Part3E4PrimitiveMeanAssembly.lean 7074b7476a1dd118978aeb81bcdc0312cb35f05e: sum_twoLongJointMean_brunGap_smooth_le, actual primitive mean bound.
- Part3RoughAuxiliarySWChartBudget.lean b5ccf10630fbe8550bbd8303e524e53b2a9afd78: uniformAuxiliarySW_of_chart_mellin_totalVariation, exact family SW C0=1, input profile, variation, scale and frequency below.
- Part3RoughAuxiliarySW.lean 39a30a2c8ba49f817e71f099f2f33589776e96eb: auxiliarySWError_sub_one_norm_le_mellin, auxiliarySWError_norm_le_large_modulus; finite estimates, not arbitrary SW.
- P5OriginalPresievedTargetTransport.lean ce46c3f580a8cf676d4d0e288a5f66359e17a759: presieved_target_mul_cover requires B.Coprime(actualSmallPrimeProduct N commonCap z), w≤z, covering caps≥z, all policy/cutoff/level data fixed. Cannot use an all-prime old native rho instead.
All identifiers/source blobs were read on baseline; historical/current kernel object closure not established by this source audit.

Exact medium output:
RestrictedMediumObligation F B C0 sigma kappa c0 =
  0<sigma -> sigma<1/100 -> 0<c0 -> 0≤kappa -> kappa≤sigma/100 ->
  (∀i, MediumAdmissible B sigma kappa c0 (F i)) ->
  UniformAuxiliarySW F C0 -> RestrictedMediumTarget F.
Target quantifies ∀A>0,∃C>0,∃x0>1,∀i with scale≥x0, norm(signedError_i)≤C*scale/log(scale)^A.
No pointwise per-atom constants. F086 C must consume the true B/Part3 supplier, not duplicate B research or assume this Prop.

Exact fallback target: primeProductSignedError k P N Q rho W sums rho(q)*sum_labelled W(t)*(1_prod≡N mod q - 1_gcd(prod,q)=1/phi(q)). Original rankWeight n N E, Q/rho from compact policy, not jointPresievedSigma. Ordinary jointAP uses original common beta w,B and chenQuotientPrimeAPError against trueLi; its identity with any HB expression requires an additional proof P10.1/R01.2. 
External inputs register only original cited theorems: ordinary Möbius SW, BV and Weil (composite Kloosterman) etc with exact original hypotheses; no new axioms. Medium estimate itself is manuscript-internal/shared.

## 1. P12/P14: exact HB chart and exhaustive role classification
Source §§2,4. T=N, original primes≥c T^a*, complete product O(T), fixed k≤k*. X=prod R_i, Xplus=2^k X, z=roughChartCutoff kStar Xplus, x=complete local scale. All constants fixed before T; no chart depends on modulus/error sign.
|ID|Direct inputs|Single output and derivation|
|---|---|---|
|P12.C01|smooth trim eta on [0,∞), threshold T^(1-kappa0)|trim=0 below threshold,=1 above twice threshold; bounded Euler derivatives on transition (each derivative separately)|
|P12.C02|C01, kappa0>0, T large|discarded complete product<2T^(1-kappa0)<T; exact centre excluded only here|
|P12.C03|chi=1 on t≤1,=0 on t≥2, psi=chi(t)-chi(2t)|sum_j psi(p/2^j)=1 by finite telescoping|
|P12.C04|C03, all k coordinates|product partition identity, retain all finite labels|
|P12.C05|R_i positive and original chart support|p_i∈[R_i/2,2R_i], Xplus=2^k X|
|P12.C06|Z_HB=(2R)^(1/3), mu_Z truncated|E=delta-1*mu_Z supported above Z_HB by divisor sum for n≤Z_HB|
|P12.C07|C06, positive factors|E^3 supported above Z_HB^3=2R; Lambda*E^3 vanishes n≤2R|
|P12.C08|C07, Lambda*1=log, binomial convolution|Lambda=Σ_{j=1}^3 (-1)^(j-1)choose(3,j)mu_Z^{*j}*1^{*(j-1)}*log on n≤2R|
|P12.C09|C08, dyadic psi support|multiply by psi(n/R) to obtain globally valid supported identity, no extra sharp group cutoff|
|P12.C10|rough projector on product|all factors rough iff product rough; unit included; log(1)=0|
|P12.C11|HB j=1,2,3|2j≤6 variables per group, each mu slot≤(2R)^(1/3)|
|P12.C12|individual rectangles meeting support, at most6 variables|prod lower endpoints≥R_i/128, from group product≥R_i/2 and ratio≤2 per coordinate|
|P12.C13|C12,dyadic complement grouping|local scale interval 2^(-7k-1)X≤x≤2^(6k-1)Xplus; exact choice of chart required|
|P12.C14|C13,z=f(2^(6k*+2)Xplus)|f(x)≤z≤x^(2/(loglog x)^3) eventually; prove f eventual monotonicity and constant-scale log bounds separately|
|P12.C15|trim C01, local comparability C13|c T^(1-kappa0)≤x≤C T|
|P12.C16|C15,kappa0<kappa/[4(1+kappa)]|T≤x^(1+kappa) eventually, since (1-kappa0)(1+kappa)>1|
|P12.C17|C15,x≤C T|c0 x≤T with c0=1/C>0|
|P14.C01|original length window [X^(3zeta),X^(1/3+zeta/4)], C13|each medium U satisfies x^(2zeta)≤U≤x^(1/3+zeta/2) eventually, fixed constant losses|
|P14.C02|finite HB slots, at least one medium|select deterministic least eligible index, independent of q, signs and heights|
|P14.C03|no medium, each slot short or long, C11, original R_i≥c'T^a*|if group all short then product≤X^(18zeta), contradict R_i/128 for zeta<a*/100 and X≤CT|
|P14.C04|three long slots each >X^(1/3+zeta/4), all others≥1|product>X^(1+3zeta/4), contradiction with O(X) for large X|
|P14.C05|C03,C04,k≥1|no-medium exactly one or two long slots; if k≥3 this branch empty|
|P14.C06|truncated mu bound (2R_i)^(1/3), R_i≤O(X)|mu slot is not long, since long threshold exponent >1/3|
|P14.C07|no-medium one-long, number of groups ≤1 (C03,C04)|short slots ≤5; product≤X^(15zeta), translate ≤x^(20zeta) eventually including fixed dyadic constants|
|P14.C08|no-medium two-long, number of groups ≤2|short slots ≤10; product≤X^(30zeta), translate ≤x^(40zeta) eventually|
|P14.C09|long slot type C06|each long integer variable is 1 or log slot, rough projector plus smooth profile/twist; no long mu|
|P14.C10|C02,C05,C09, all dyadic/HB labels|exhaustive disjoint role owner and exact signed scalar (HB coefficients retained)|
C03/C07/C08 depend on true complete-scale comparability; no assertion for arbitrary k without the no-medium contradiction. C13/C14 and exact identity of local chart remain open until actual definitions/receipts bound.

## 2. P15.1/A08: medium supplier input card (every conjunct)
Use actual MediumAtom with U selected slot, V complement dyadic scale, Q_i actual 3 groups, residue=T (integer), alpha interval common. Exact MediumAdmissible conjunction, no omitted gates.
|ID|Direct input|Output|
|---|---|---|
|P15.M01|P14.C01, dyadic scales|1≤U,V,Q1,Q2,Q3 and exp(exp(1))<x=UV (each scalar separate)|
|P15.M02|P12.C16,C17, integer residue positive|c0*x≤natAbs residue≤x^(1+kappa)|
|P15.M03|P08.16, actual group lengths|Q1<U*x^(-sigma)|
|P15.M04|P08.17|U² Q2 Q3²<x^(1-8sigma)|
|P15.M05|P08.18,theta=7/32,residue=T|T^theta U Q1 Q2^5 Q3²<x^(2-15sigma)|
|P15.M06|P08.19,theta=7/32|U^(1+2theta) Q1 Q2^(5-2theta) Q3^(2+2theta)<x^(2-15sigma)|
|P15.M07|actual alpha=e*rough*h*n^(it), e=1 or mu, |h|≤1|norm alpha≤1 on actual alphaCarrier; unit twist, retain correct signed choice|
|P15.M08|P12.C14,actual rough support|alpha(n)≠0,p prime,p|n -> x^(1/(loglog x)^3)<p|
|P15.M09|complement grouping, ≤6k*-1 slots, fixed divisor order|norm beta≤tau(m)^B after extracting fixed log scalar; exact coefficient identity|
|P15.M10|P09.1–4, fixed three-group partition|norm gamma_i≤1 for each i, including small-beta attachment|
|P15.M11|same physical coprime modulus support, global collisions separately|gamma_i(q)≠0 -> gcd(q,T)=1 for EACH factor; need actual restriction identity, cannot infer pointwise from cancellation of total rho|
|P15.M12|P15.M07,actual profile variation ≤C log^B x and |t|≤log^B x, x≤2^(6k*+2)Xplus, U>1,V≥1|UniformAuxiliarySW F 1 via uniformAuxiliarySW_of_chart_mellin_totalVariation; exact all-family hypotheses must be discharged|
|P15.M13|M01–11, assemble conjunction|MediumAdmissible B sigma kappa c0 for every atom in family|
|P15.M14|M12,M13,0<sigma<.01,0≤kappa≤sigma/100,c0>0, true B/Part3 proof|RestrictedMediumTarget F (uniform family bound); SHARED ROOT OPEN|
|P15.M15|M14, product mass identity, exact q triple convolution|actual medium chart signed error equals MediumAtom.signedError (real cast to complex, restore scalar once)|
M12 exact inputs: kStar, Xplus(i), frequency t(i), signed(i), profile f_i:R→C, threshold X, constants B,C≥0 as appropriate; hU/hV/hscale/hprofile/hcoeff/hvariation/hfrequency universally before varying i. Supplier proves C0=1; confirm dependency and current object.
M14 not an executable single theorem application until shared root actual proof supplied and closure checked. It must be tracked as dependency on B's remaining proof blueprint, not solved by declaring an axiom.

## 3. A02–A06 actual rough SW (source §5)
Prioritize real source use; the following are math assertion candidates for missing supplier edges, not instructions to redo compiled declarations.
|ID|Input|Output|
|---|---|---|
|A05.S01|rough alpha norm≤1, n≤H, k>0,z>0|nonzero term removed by auxiliary coprime filter implies ∃p|k,p|n,p>z|
|A05.S02|S01, fixed p>z|number of removed positive multiples≤H/p≤H/z|
|A05.S03|S02, prime factors of k ≤tau(k)|total removed mass≤tau(k)*H/z by union bound|
|A05.S04|S03, progression and exact mean separately, phi(q)≥1|auxiliarySWError(k)-auxiliarySWError(1) norm≤2*tau(k)*H/z; existing auxiliarySWError_sub_one_norm_le_mellin includes unit twist|
|A05.S05|all q>0, H≥3, norm alpha≤1|large-q trivial bound H/q+2+H*C log H/min(q,H), existing theorem; use U positive power of x to absorb +2|
|A05.S06|z window, h=2 floor(loglog x)^2|y=z^(h+1)=x^o(1), eventually y<U^(1/4) for U≥x^xi|
|A05.S07|Brun upper/lower supports and binomial identity|0≤upper-rough≤gap; gap density≤H(z)^(h+1)/(h+1)!|
|A05.S08|squarefree ell and Möbius multiplication|mu(ell v)=mu(ell)mu(v)1_gcd(v,ell)=1|
|A05.S09|E fixed prime set|mu(v)1_gcd(v,E)=1 = Σ_{w|v, all primes(w)|E}mu(v/w) by multiplicative convolution|
|A05.S10|original w≤V^(1/4), ell≤U^(1/4)|small inner scale≥U^(9/16), since V≥U^(3/4), V/w≥V^(3/4)|
|A05.S11|large w source bound, fixed q small|tail≤2 V^(7/8)tau(E)^2; real divisor-series argument still required|
|A05.S12|S11, sum ell≤U^(1/4)|sum (U/ell)^(7/8)≤8 U^(29/32) times tau(E)^2 bound (E=ell with q-related restrictions as original); exact fixed divisor weighted sum needed, not multiply by count U^(1/4) directly|
|A05.S13|S07–12, original classical unrough mu SW|small q signed rough mu SW; unsigned rough 1 separate CRT count|
|A05.S14|S04,S05,S13,z lower, fixed log exponents|all k,q,b primitive uniform SW; choose thresholds before varying atom|
|A06.S01|real h variation and bounded |t|, n>0|twist variation via derivative it/n (norm |t|/n), integrated over dyadic interval|
|A06.S02|A06.S01, profile variation, partial summation|log^fixed loss in small-q SW; choose stronger input accuracy first|
|A06.S03|A05.S14,A06.S02, actual family identity|actual medium UniformAuxiliarySW F 1 as M12|
S11/S12/S13 and any original source theorem not already verified remain expansion containers; current high-level chart SW source exists, so trace actual proof dependency before implementing anything.

## 4. A15/A16: long-core supplier cards and explicit budgets
Source §§6–9. h=2 floor(loglog x)^2, y=z^(h+1), eps_x=H(z)^(h+1)/(h+1)!, D=complete modulus cap≤x^Theta_loc, S_short mass≤M log^B x.
|ID|Direct input|Output|
|---|---|---|
|A15.L01|fixed P(z), h even|Brun lower≤rough≤upper, upper≥0, gap≥0; lower may be negative|
|A15.L02|q arbitrary, delete p|q in P(z)|0≤A_q-V_q≤g_q≤eps_x; finite inclusion-exclusion; exact deleted-prime mean|
|A15.L03|A05.S06, prime harmonic estimate, factorial|y≤x^epsilon for every fixed epsilon>0, eps_x≤log^-A x for every fixed A; no growing divisor order|
|A15.L04|original one-long interval, primitive a mod q, m nonunit|progression and mean both zero, no inverse|
|A15.L05|m unit, original interval counts|fixed m discrepancy ≤2 for unweighted sharp interval; existing part3LongSlotRemainder_abs_le_two|
|A15.L06|L01,L05, divisor expansion, same mean|actual rough interval error ≤2 shortMass Σ|rho|*(#upperDiv+#gapDiv)+2 shortMass*U Σ|rho|/phi*eps_x; existing part3LongSlotBrunRoughSignedError_norm_le_of_prime_cap|
|A15.L07|actual short mass and modulus mass|shortMass Σ|rho|≤x^theta' for fixed theta'<1, use 20zeta+Theta_loc<1 and fixed log loss|
|A15.L08|complete scale M U~x, fixed reciprocal totient mean|shortMass*U*Σ|rho|/phi≤C x log^K x|
|A15.L09|L03,L07,L08, z≥1, z≤x^(2/loglog³x), prime support, q>0 and gcd(a,q)=1|eventually_longSlot_brunRough_logAccuracy, for any integer A and epsilon>0; one common threshold|
|A15.L10|actual smooth/twisted weight, variation, all subintervals L09 uniform|partial summation transfers to complex smooth weight on actual interval, pay stronger log exponent; not an automatic instance of L09|
|A16.L01|two-long q>0,gcd(a,q)=1, m nonunit|both sides zero; q=1 identically zero|
|A16.L02|m unit, Schwartz f,g, U,V>0, full carriers|double periodization exact expression with Kloosterman minus Ramanujan product/phi; actual residue a*m^-1|
|A16.L03|j=0, S(0,k)=c_q(k), c_q(0)=phi(q)|first frequency axis cancels exactly|
|A16.L04|k=0, primitive a*m^-1, S(bj,0)=c_q(j)|second frequency axis cancels exactly|
|A16.L05|j,k nonzero, original composite Weil bound and Ramanujan bound|absolute Fourier kernel bound tau(q)sqrt(q)gcd(j,k,q)^.5 + gcd(j,q)gcd(k,q)/phi(q)|
|A16.L06|H>0,d≥1, decreasing summand|Σ_{j!=0,d|j}(1+|j|/H)^-2≤2H/d by sum-integral comparison|
|A16.L07|L05,L06, Fourier decay, divisor expansions|fixed m core ≤C_f C_g [sqrt(q)tau(q)+tau(q)^2/phi(q)] up to fixed absolute factor; use ζ(3/2) and φ(d)/d≤1|
|A16.L08|L07, |rho|≤tau(q)^J log^B x,D cap|summed core O(M D^(3/2) log^C x), fixed divisor mean|
|A16.L09|L01, 0≤r_i≤U_i, U_i-r_i≤G_i|0≤U1U2-r1r2≤G1U2+U1G2 by expanding (U1-r1)U2+r1(U2-r2)|
|A16.L10|L09, real smooth majorants F≥|f|,G≥|g|, complex alpha|rough-vs-upper discrepancy ≤|Delta(positive gap)|+2 exact primitive gap mean; no order on complex sequence|
|A16.L11|L08, divisor expansion d,e≤y|expanded upper/gap error O(M y² D^(3/2) log^C x); profiles at U/d,V/e unchanged scaled norms|
|A16.L12|L02, exact coprime smooth mass, primitive count inversion|gap one-factor mean≤U φ(q)/q * const eps_x + O(y tau(q) norm); upper analogous with A_q≤2|
|A16.L13|L12, product gcd iff each coprime, fixed reciprocal totient sums|actual two-long gap mean O(log^C x)[MUV eps_x+M(U+V)y+M y²]|
|A16.L14|L10,L11,L13|rough smooth error E4 bounded by four original terms; use actual Part3TwoLongRoughSigned and E4 mean providers, exact carriers and signed weights|
|A16.L15|sharp individual interval I⊂[U,2U], delta=log^-B x|smooth h_I, positive k_I error envelope, integral k_I≤C delta; handle interval shorter than delta U|
|A16.L16|L15, original smooth C² construction|N1(k_I)≤C, N2(k_I)≤C delta^-2; actual f,g multiplication fixed log norms|
|A16.L17|L14 applied to positive strips, L12 mean, original two intervals|strip count+mean ≤O(log^C x)[x delta+M(U+V)y+M y²] + rough smooth error; choose B after fixed orders|
|A16.L18|L17, actual two-long profile and original interval owner|transfer rough smooth error to rough sharp individual interval; does not license arbitrary coupled sharp domain (P07)|
Existing source exact two-long inputs: Q,A,S,T,P finite carriers; a,R,J,z,h; U,V>0; R≥1; Q⊆Ioc 0 R; a coprime each q; norm rho≤tau(q)^J; P primes≤z; even h; Schwartz F,G vanish for negative arguments, contain sampled supports, imaginary parts zero for majorants, norm f/g≤real F/G, Fourier decay C/(1+|t|)^2,D/(1+|t|)^2, 0≤E≤1 and factorial gap≤E. Fixed log multiplier must be factored out. Match each in construction; no arbitrary choice of majorants or frequency constants.
L02–L08,L12–L18 need exact declaration and receipt mapping, remaining proof-valued suppliers; do not claim all are primitive.

## 5. Power budgets: deterministic arithmetic leaves (E4/E5)
Set d1=1-(20zeta+Theta_loc)>0,d2=1-(40zeta+1.5Theta_loc)>0. Let long scales U,V≥x^nu for fixed nu>0; M U~x or MUV~x; choose epsilon=min(d1,d2,nu)/8>0. After threshold y≤x^epsilon. Every fixed log^C x≤x^epsilon eventually (C can depend on desired accuracy, not x).
|ID|Inputs|Output|
|---|---|---|
|P15.LB01|one-long M≤x^(20zeta), D≤x^Theta_loc|M*y*D≤x^(1-d1+epsilon)≤x^(1-7epsilon)|
|P15.LB02|one-long MU≤C x,U≥x^nu|M*y≤C x^(1-nu+epsilon)≤C x^(1-7epsilon)|
|P15.LB03|two-long M≤x^(40zeta), D≤x^Theta_loc|M*y²*D^(3/2)≤x^(1-d2+2epsilon)≤x^(1-6epsilon)|
|P15.LB04|MUV≤C x,U,V≥x^nu|M(U+V)y≤2C x^(1-nu+epsilon)≤2C x^(1-7epsilon)|
|P15.LB05|MUV≤C x, U,V≥x^nu|M*y²≤C x^(1-2nu+2epsilon)≤C x^(1-14epsilon)|
|P15.LB06|LB01–05, fixed log^C x, epsilon>0|each power term O(x^(1-5epsilon)) or stronger, hence O_A(x/log^A x) for every fixed A|
|P15.LB07|MU or MUV≤C x, eps_x arbitrary log saving|main gap term x eps_x log^C x≤C x/log^A x after asking exponent A+C|
|P15.LB08|LB06/07, E4/E5 supplier actual types|one-/two-long role uniform local error, threshold before chart, coefficients and residue|
These arithmetic inequalities are directly derived from source inequalities (iv). They do not close the actual analytic suppliers. If Theta_loc, zeta, nu not simultaneously available from actual coefficient gates, block the role rather than changing constants.

## 6. P16: exact recombination and target barrier
|ID|Direct input|Single output|
|---|---|---|
|P16.C01|actual labelled source, nonzero product support B|primeProductSignedError_eq_fibreError, preserves exact primitive mean and rho|
|P16.C02|P12.C03–10, true HB prime-power correction, Fourier chart identities, actual coefficient signs|for each b∈B, mass(b)=residual(b)+Σ scalar_j*chartMass_j(b); exact product fibres, not only total mass|
|P16.C03|C02|primeProductSignedError_eq_sum_chartErrors; linearity of complete-product kernel|
|P16.C04|C02, actual residual mass|finiteProductSignedError_norm_le_residual; payment for progression and coprime mean separately including b=T|
|P16.C05|P09.8, finite restoring scalars, chart count, Fourier L1|fixed log^K loss, K independent of N; do not count H^dimension when L1 budget used|
|P16.C06|actual local bounds for all roles, low-rank BV, x∈[cT^(1-kappa0),CT]|log x≥c' log T for T large; x/log^a x≤C' T/log^a T|
|P16.C07|target A>0, C05,C06|choose integer local exponent ≥A+K+2, all role thresholds before chart|
|P16.C08|C03–07, trim/proper-power/collision/frequency/centre payments|smooth PP bound O_A(T/log^A T), actual same rho; separate ordinary and fallback families|
|P16.C09|ordinary C08,P10.1,R01.2,P07.B13–19|actual jointAP bound with fixed common beta, exact trueLi/centre identity; sharp residual not solved|
|P16.C10|fallback C08,F03–05,P10.2,P07 actual rank boundary|actual sum_{k<12}primeProductSignedError, same compact Q/rho; finite 12 ranks; exact selector license still missing|
|P16.C11|C09,C10,singularSeries≥positive constant|each O(N/log³N)≤requested positive H_N reserve eventually, H_N=S N/log²N|
|P16.C12|C11,L05,R01/R02, original selected mask domain|consume correct actual terminal, no arbitrary arithmetic E uniformity; exact same mask E on all terms|
A proof for E=False or particular finite paired mask may not be promoted to arbitrary E. The native reduction's algebraic ∀E does not establish PP's geometric conditions. If using P07 positive split candidate rather than sharp PP, must explicitly audit consumer; do not change locked P16 output silently.

## 7. Remaining design and construction lock
This file deepens P12/P14/P15/P16 and A05/A06/A15/A16. Still missing: actual P08 factor partition and P09 coefficient tensor proof DAG; P13 mixed derivatives/tails; P07 sharp or consumer-approved positive boundary route; A09–A14 true medium spectral/Gram proof from B, actual exact declaration and receipt; E09/E10 real H248 count semantics; original n48 bytes and numeric cell supplier; full current exact-type/value-DAG and object verification. No claim all listed leaves atomic (especially C13/C14, A05.S11–13, A16.L02/L07/L12/L15–18, C02/C04/C09/C10). Next design scope: P08/P09 exact coefficient identity and P13 Fourier tail, then joint dependency inventory against B's actual blueprint. Construction explicitly locked until all design gates pass; no fake percentage or accepted-node counts. 
