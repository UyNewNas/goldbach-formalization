# F086 V30 — actual lower receiver finite proof and fixed-rank coprime payment

Baseline V29 d8b4700747363f6169749629f1a3ebb8a76bbdf5. DESIGN ONLY. No Lean writes/builds or numerical reruns. Preserve F086 S1 E=false, original positive joint U10+U11, H248, n48, K0 and frozen B48. This proves the finite lower count algebra at arbitrary admitted fixed marked rank and the elementary coprime payment; the analytic PP licence is not supplied. Correct V29: anchors are fixed EXPONENTS, not N-independent real prime cutoffs; use a fixed buffered residual level per chart. Four-slot receiver is only a specialization, not the whole feedback graph. Use rounded lower policy for the actual PP/count/density; exact ordinary lower is only density comparator.

## 1. Exact source declarations and proposed types

Inspected source, not kernel receipts:
- FirstExitTree.lean f2ba680e0341b9391580d9521e3cdf9effb083b7: firstExitRetainedPolynomial_eq_product_add_correction, integerDivisorIndicator, finiteIntegerRoughIndicator_eq_indicator.
- FirstExitPresieveProjection.lean 7882597397f241daa195ea29e11e2f447c4a8b85: firstExitCorrection_nonpos_of_odd_retained, firstExitPresieveProjection_lower_of_odd_retained.
- FirstExitGenericModuli.lean 82ba6ca19f6099b61f6edee88626a168eac0fac9: firstExitRetainedPolynomial_eq_retainedModuli_sum, firstExitRetainedModuli_squarefree, ...primeFactors_mem, firstExitRetainedCoefficient_abs_le_one.
- RoughPrimeUniverse.lean 83eed818d7e7330ddcf6bcff790a93c884a1263c: literal membership, nodup, prime, lower/upper, target-prime-deletion.
- ActualPrimePresieveSplit.lean b4c93c70c999b64a36cda48cbce22a89446fa5b2: roughPrimeUniverse_split, roughPrimeUniverse_small_eulerProduct, reciprocalTotientPrimeWeight_mem_Icc, primeFactors_prod_reciprocalTotient.
- ActualSmallRoughAttachment.lean e240dc345863d3341fb32264ecd57e05a0094603: actualSmallRoughIndicator_mul_interval, actualSmallRoughIndicator_nonneg. Existing actualSmallRoughRho_majorant is UPPER-only.
- SmallRoughAttachment.lean 8eadffec1c24e742bd12906d02be91d2bb5209c4: smallRoughRho, signSensitiveAttachment_eq_smallRough_physicalDivisorSum, abs_smallRoughRho_mul_le_one, zero off support.
- SignSensitiveAttachment.productTarget_le_signSensitiveAttachment, SmallRoughDensityError.physicalDensitySum_smallRoughRho_error.
- P5OriginalOrdinaryPresievedQuotientUpper.lean 1658e8939479582bc3c0cf74f92ba93ccb140e45 uses currentChen_quotient_sum_supportedDivisorSum and chenSiftedQuotientPrimeSource_eq_coprime_filter. These finite identities are direction independent.

Proposed single generic lower compiler for ANY policy P : Bool -> List Nat -> Bool retaining every odd selected prefix (P false pre=true), including rounded V11 lower. For N,cap,w,z,Bbeta:
 C=roughPrimeUniverse N cap w z; S=actualSmallRosserSupport N cap w;
 D=firstExitRetainedModuli P C; c(d)=real(firstExitRetainedCoefficient P C d);
 betaMinus=actualSmallRosserMinus N cap w Bbeta; betaPlus similarly.
 Q=smallRoughModuli S D;
 rho(q)=-smallRoughRho S D (fun d => -c(d)) betaMinus betaPlus q.
Never use upper-only fixedRoughSupport or negate an upper Rosser weight. S is the DIVISOR FINSET, not a prime set. hB:1<Bbeta, w<=Bbeta, w<=z<=cap. No level or asymptotic input in finite algebra. For exact/rounded lower policy, additional support constraints from V11.

## 2. Complete finite lower pointwise derivation

Let n be natural (integer case via natAbs). Set h(p)=1 if p|n, 0 otherwise, h in [0,1]. For root mass 1 and positive sign true, firstExitRetainedPolynomial_eq_product_add_correction gives
 T_P = product_{p in C}(1-h(p)) + firstExitCorrection P h [] true 1 C.
Correction <=0 by firstExitCorrection_nonpos_of_odd_retained with P false pre=true. The product equals I_r=actualIntervalRoughIndicator N w z (n:Int) by literal universe membership and cap coverage (same finite indicator proof as existing odd upper).
For d in D, squarefree and all prime factors in C, product_{p|d} h(p)=1_{d|n}. For d=1 empty product and 1|n; n=0 all d divide it; no Nat.divisors n required. Proof: if d|n every p|d divides n; converse use squarefree primeFactors product=d and pairwise coprime divisibility multiplication. Thus existing generic polynomial sum gives L_r=supportedDivisorSum D c n=T_P<=I_r.

Let I_s=actualSmallRoughIndicator N w n>=0, B_-,B_+ be supportedDivisorSum S betaMinus/Plus n. ActualSmallRosser sandwich gives B_-<=I_s<=B_+.
Negate L_r<=I_r to -I_r<=-L_r. By finite sum linearity -L_r=supportedDivisorSum D (-c) n. Apply EXISTING productTarget_le_signSensitiveAttachment with target=-I_r, coefficient=-c, I=I_s (no sign requirement on target in that theorem):
 I_s*(-I_r)<= signSensitiveAttachment D (-c) B_- B_+ n.
Small and rough supports separated by w: hsmall from actualSmallRosserSupport_smallPrimeSupportedAt; hrough from generic firstExitRetainedModuli_squarefree and ...primeFactors_mem and mem_roughPrimeUniverse_lower. Apply signSensitiveAttachment_eq_smallRough_physicalDivisorSum. Negate inequality, and commute negation through the finite sum defining physicalDivisorSum:
 physicalDivisorSum Q rho n <= I_s*I_r=actualSmallRoughIndicator N z n.
The last equality is actualSmallRoughIndicator_mul_interval. This proves lower pointwise for BOTH exact and rounded P with the SAME finite construction. No lower count nonnegativity or extra lower coefficient assumption.

Support: each q in Q uniquely q=e*d, e in S,d in D. Distinct prime ranges yield gcd(e,d)=1, squarefree q and q coprime N. At occupied product abs rho<=1 by abs_smallRoughRho_mul_le_one with -c; outside Q use smallRoughRho_eq_zero_of_not_mem. For rho(q)!=0 both c(d) and selected beta(e) nonzero (exact fibre evaluation). V11 rounded support gives d<R; actualSmallRosserMinus/Plus_active gives e<Bbeta, so q<R*Bbeta. Full displayed Q may contain huge zero rows; all cap and error estimates must restrict to ACTIVE support or explicitly filter rho!=0. Filtering gives exactly same divisor sum/density/AP/centre, including unit q=1.

## 3. Complete finite quotient receiver (one row, then original labels)

For every actual prefix b use exactly chenQuotientPrimeSource N b, and its literal sieve-filtered subsource at z. The source identity in P5OriginalOrdinaryPresievedQuotientUpper.lean is:
 sum_{n in chenQuotientPrimeSource N b} supportedDivisorSum Q rho n
   = sum_{r in Q} rho(r)*(chenPrimeAPCount N N (b*r)-chenCentrePrimeAPCount N N (b*r)).
This is currentChen_quotient_sum_supportedDivisorSum with arbitrary Q,rho; inspect exact argument casts when implementing. No positivity hypothesis. Apply the pointwise LOWER inequality to each quotient; use chenSiftedQuotientPrimeSource_eq_coprime_filter and currentChen_actualSmallPrimeProduct_eq_sieveProduct with cap>=z. Equality of physicalDivisorSum and supportedDivisorSum follows by sum_filter. Therefore
 sum_{r in Q} rho(r)*(AP(b*r)-Centre(b*r)) <= #chenSiftedQuotientPrimeSource N b z.
This is quotient_lower, not an assumed lower arithmetic bound. For a fixed original chart and z_src(t), choose fixed exponent u_hi with N^u_hi>=z_src(t), below all old marked primes, and z=N^u_hi. Monotonicity of literal sieve carrier gives #S(z)<=#S(z_src). Transitivity yields lower source row. Use exact source identity only where row is literal quotient source; arbitrary output masks are NOT equivalent to an AP count. Original source-mask differences separately paid as V7/V27; if a mask removes terms lower bound needs subtract the actual removed count.

Let M be the finite original labelled prefix rows (any fixed rank k, original occurrence and nonnegative fixed mark weight a(m)); each has prefix b(m), and residual rho_m,Q_m. Form marks (m,r), full modulus q=b(m)r, and sigma(q)=sum_{(m,r):b(m)r=q} a(m)rho_m(r). Finite fibre sum identity for every F:
 sum_m a(m) sum_r rho_m(r)F(b(m)r)=sum_q sigma(q)F(q).
Proof by Finset.sum_sigma + sum_fiberwise_of_maps_to, then sum_mul. No injectivity premise for identity. Use exact original top-four injection only for that specific family. For general fixed rank, largest k prime factors (with multiplicities) recover the prefix multiset because residual primes strictly below ALL old marks; at most k! orders per occurrence. With finitely many occurrences J0 and bounded a<=A0, |sigma(q)|<=J0*k!*A0=:C_sigma. If actual labels have additional fields, establish finite multiplicity from original occurrence dictionary; do not use this bound for arbitrary extra labels. At a fixed ordinary chart prefix and residual coprime by strict ceiling, so phi(b*r)=phi(b)phi(r). Full modulus active support <=N^theta for some fixed theta<1 by V11/V12. Thus after fibre sum:
 C_lower <= Count_original,
 C_lower=li(N)*Density(sigma)+SignedAP_li(sigma)-SignedCentre(sigma).
Identity by definition of AP error and distribution of finite sums; no sign of rho assumed. For each original lower source W1/W2/BH leaf use its own actual prefix length/occurrence and source dictionary; do not force all onto U10/U11 four slots.

## 4. Complete density direction, exact comparator vs actual rounded lower

For g(p)=1/(p-1), define V_s, V_r as original Euler products; all p odd since N even, so positive. Dens_P=sum_{d in D} c(d)/phi(d). From generic polynomial identity and primeFactors_prod_reciprocalTotient this is T_P(g). Let P0 be exact ordinaryParityRosserPolicy true R; with z<=sqrt R and cap>=z, dictionary and ordered roughPrimeUniverse_split give
 M_full^- <= V_s Dens_P0
 by firstExitPresieveProjection_lower_of_odd_retained. V11/13 show |Dens_P-Dens_P0|<=e_mesh*V_r eventually by fixed affine strips, not AP differences. Hence M_full^- - e_mesh V_z <= V_s Dens_P.
Use physicalDensitySum_smallRoughRho_error with c'=-c and delta=V_s E. It gives
 0<= Dens(-rho)-V_s*(-Dens_P)<=V_s E A_r,
 A_r=sum_{d in D}|c(d)|/phi(d).
Negation yields V_s Dens_P-V_s E A_r<=Dens(rho)<=V_s Dens_P. Absolute rough Euler bound:
 A_r <= product(1+g); A_r/V_r<= product((1-g)^-2)=V_r^-2.
V13 actual power_ratio gives V_r>=omega/(2u) eventually, hence attachment loss relative to V_z <=4 E(u/omega)^2. V10 choose beta precision before N to make it <=e_beta. Combining:
 Dens(rho)>=M_full^--(e_mesh+e_beta)V_z.
ActualRosserLowerThreshold at fixed u>0,s=r/u>=2 and cap>=N^u implies M_full^->=V_z*(f(s)-e_base), with R=N^r, f as actual source factor. Therefore Dens(rho)>=(f(s)-e_base-e_mesh-e_beta)V_z.
All analytic estimates applied to exact comparator only for density. Rounded rho remains the SAME coefficient in count and signed PP. For s<2 lower base zero and use count nonnegativity; s=2 no positive ordinary defect assumed. For an upper/lower fixed chart choose exponents u_lo<=physical cutoff exponent<=u_hi and one buffered r fixed before N; at legal comparison charts continuity of ordinary A,a pays buffered parameters. Enhanced H/h cannot be introduced by density substitution.

## 5. Elementary exact coprime payment for F086 fixed-rank families

This closes a local arithmetic obligation distinct from F043. For any bounded weight W on labelled prime tuples of fixed rank k>=1 with product m<=N, each slot p>=N^eta (eta>0), and actual finite modulus support q<=N^theta, |sigma(q)|<=C_sigma, define
 M=sum_t W(t), M_q=sum_t W(t)1_{gcd(m,q)=1}, A_q=sum_t W(t)1_{m≡N mod q}.
Assume 0<=W<=A0; rank zero m=1 correction exactly zero. Exact identity per q:
 A_q = M/phi(q) + (M_q-M)/phi(q) + (A_q-M_q/phi(q)).
Multiply same sigma(q) and sum. This is the rank-k F044 identity, no distribution theorem.

Uniform harmonic modulus bound: n/phi(n)=sum_{d|n} mu(d)^2/phi(d), by prime product expansion. Thus sum_{q<=X}1/phi(q)
 <= (1+log X)*sum_{d<=X}mu(d)^2/(d phi(d))
 <= (1+log X)*prod_{p<=X}(1+1/[p(p-1)])
 <= exp(1)*(1+log X).
Last bound uses log(1+t)<=t and telescoping sum_{n>=2}1/[n(n-1)]=1. Exact finite expansion and harmonic integral comparison; no Mertens needed.

If gcd(m,q)>1 at least one slot p divides q. Number of distinct p>=N^eta dividing q is <=theta/eta from product<=q; use ceil(theta/eta)+1 as integer bound. For fixed slot and such p, remaining ordered k-1 natural factors product<=N/p. For j>=1, #ordered j positive integers product<=Y <=Y*(1+log Y)^(j-1): j=1 floor Y<=Y; induction summing first factor uses harmonic <=1+log Y. For j=0 one empty tuple <=Y when Y>=1. Therefore for k>=1 the number of removed tuples <=k*(ceil(theta/eta)+1)*N^(1-eta)*(1+log N)^max(k-2,0). Multiply A0. For all q simultaneously:
 |sum_q sigma(q)*(M_q-M)/phi(q)| <=
 C_sigma*A0*k*(ceil(theta/eta)+1)*exp(1)*N^(1-eta)*(1+log N)^(max(k-2,0)+1).
Divide by H_N>=twinPrimeConstant*N/log^2 N; tends to zero since eta>0 fixed. This proves actual uniform correction for every fixed-rank labelled switched family with positive floor and bounded multiplicity, independent of F041/F043. Sum finite occurrences/ranks, keep their weights. No coprimality substitution in PP itself.

For ordinary rank-one prime source p<=N, no prime floor needed: #primes p|q <=log q/log 2 for q>=1. Hence total correction <=C_sigma*exp(1)*(1+theta log N)*theta log N/log2=o(H_N). If PP uses long prime range only, same bound applies to that range. Centre correction separately: if actual chenCentrePrimeAPCount counts p|N, bound by omega(N)<=log N/log2 per active modulus; total <=C_sigma*N^theta*log N/log2=o(H_N). If exact source uses another centre predicate, bind its existing bound rather than assume this identification. Rank-one AP mean may use pi(N) and then asymptotic pi(N)log N/N->1 for the MAIN term; if converting to trueLi before signed PP, require quantitative pi-li saving times the absolute density harmonic bound above, not merely asymptotic equivalence. Actual PP caller still needs F043 rank-one and exact long/short scale split. No claim the entire shared F044 module is accepted.

## 6. Atomic construction nodes (all proposed declarations; finite proofs specified)

| ID | Direct inputs | Output / exact derivation |
|---|---|---|
| LR01 | P retains odd, h in [0,1] | root correction<=0 via existing theorem |
| LR02 | literal carrier, cap>=z | product(1-h)=I_r |
| LR03 | squarefree d, prime factors in carrier | product h=1_{d|n} including d=1,n=0 |
| LR04 | LR01–03, generic polynomial sum | rough lower divisor sum<=I_r |
| LR05 | actualSmallRosser sandwich | B_-<=I_s<=B_+ |
| LR06 | LR04, negation, finite sum | -I_r<=supportedDivisorSum(-c) |
| LR07 | LR05/06, I_s>=0 | existing productTarget_le_signSensitiveAttachment |
| LR08 | small/rough separated support | existing exact physical attachment identity |
| LR09 | LR07/08, sum_neg, actual indicator split | physicalDivisorSum rho<=full indicator |
| LR10 | unique fibre, abs bounds | rho bounded and zero off support |
| LR11 | squarefree, disjoint primes, target deletion | squarefree and coprime full residual |
| LR12 | active coefficient, rounded rank gates, beta active | active cap R*Bbeta |
| LR13 | LR09, exact literal count filter | lower weighted divisor sum<=quotient count |
| LR14 | existing currentChen_quotient_sum_supportedDivisorSum | exact lower AP-minus-centre row |
| LR15 | fixed exponent upper cutoff | lower row<=original row |
| LR16 | original mark weights, finite fibre sum | exact physical sigma pushforward |
| LR17 | old largest k slots, bounded occurrences | uniform coefficient bound |
| LR18 | LR16, phi multiplicativity, AP identity | same-rho count/main/PP/centre |
| LD01 | exact P0, actual split/projection | M_full^-<=V_s Dens_P0 |
| LD02 | rounded P, V11/V13 | |Dens_P-Dens_P0|<=e_mesh V_r |
| LD03 | small beta density, c'=-c | directed attached lower density |
| LD04 | Euler expansion, power_ratio | absolute mass ratio<=4(u/omega)^2 |
| LD05 | beta choice, fixed-s lower threshold | Dens(rho)>=(f-e_total)V_z |
| CP01 | finite prime product | n/phi(n) divisor expansion |
| CP02 | finite harmonic sum, telescoping | sum 1/phi<=e(1+log X) |
| CP03 | label product, positive floor | uniform removed-slot prime count |
| CP04 | induction on tuple rank | ordered product counting bound |
| CP05 | CP02–04, same sigma | fixed-rank coprime correction=o(H_N) |
| CP06 | rank-one omega(q) bound, CP02 | rank-one correction=o(H_N) |
| CP07 | exact centre predicate or source bound, active cap | centre=o(H_N) |
| LR19 | LR18, LD05, CP06/07, actual F043 | real ordinary lower anchor (OPEN analytic leaf) |

LR01–18, LD01–05, CP01–07 have finite/elementary or previously specified source derivations; implementation and exact dependency binding remain. LR19 is not proved until actual signed PP for the SAME rounded rho is licensed and accepted. Upper analog uses existing sign direction, but must also bind rounded rather than exact native coefficients. Positive sharp U still needs actual F023/F037/F043 and original K0; no substituting coarse V28 or K1 without recost. H248/Seed/n48 directed witnesses unchanged, no new compiled nodes. F086 DESIGN_OPEN / construction LOCKED. No new axiom/sorry/admit/native_decide/unsafe.
