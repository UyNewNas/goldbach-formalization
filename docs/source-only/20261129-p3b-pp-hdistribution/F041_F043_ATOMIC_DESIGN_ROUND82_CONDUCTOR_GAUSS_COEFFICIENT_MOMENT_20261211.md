# Round 82 — conductor-dependent twisted coefficient bound and conductor-class sample moment

Baseline d898cd68a947c59ac73595d371ffd1543fe7b2c4; B head rechecked. DESIGN ONLY. Frozen 1106, literal rho, original S1/S2, hTail, F041 canonical eight fields and NumericGates unchanged. New elementary bound for the multiplicative coefficient of the actual squared inner phase with explicit conductor and alias loss; use a second moment of the r1 sample on each conductor class to enlarge the paid range. No Lean edit/compile/new external theorem/axiom or accepted formula. No complete high-conductor estimate or actual row census.

## S01 exact source and parameters

Read R81 blob 54354d93898e4e1725ad6bc389d3d7a36d33aac1 at baseline, R80 center, and pinned original analytic appendix 7cf3bbb16cd8924565eb439e474e0674f04631da ana:W2-definition/ana:W3-definition. Use sharp R75 retained q positive majorant (not R76 smooth), n1,n2~U, n2=n1-dfq, a=df signed nonzero, f signed dyadic |f|~F, d positive integer original small-factor, dFQ<=C U. c=n1*r2*s2, C*=URS, r1,r2~R,s2~S, b=r1*n2 unit modulo c. Iq exact interval independent of r1,s,h. s~S, gcd(s,Nc)=1, h signed 0<|h|<=H with actual interval indicator omega, |lambda'_s|<=1, H>=1 on nonempty support. All lengths polynomial in x. W*=U²R²S³, original Cauchy Wbare²<=x^eps U²/(d Q²R²S³) W3_q. R75/77 positive outer cuts leave gcd(Nf,c)=G_N<x^(4sigma), gcd(a,c)=g<x^(4sigma), c_pow<x^(12sigma); other cuts as originally specified. Original G1/G2 H/S<=x^(-9sigma+eps). In R71 class R79 alias-free conditional CRT mean holds; R80 principal-on-c1 part paid. Use exact R81 M(chi)=R_chi Q_chi, Zhat(chi)=phi(c)^-1 sum_{b unit} Z(b)conj(chi(b)), Z=|A_c(b)|². Centered modes chi1 nontrivial. All new cuts applied only to this representation, not additive R76. Retain old R81 payment D<=sqrt(RQ)x^(2sigma), and all D|a. No actual row census; illustrative exponents below are explicitly relaxed compatible scale choices.

## G01–G04 twisted coefficient with exact imprimitive Gauss expansion

G01 For nonprincipal chi mod c with primitive conductor D>1 dividing c, use R81 H01/H02 proof of primitive Gauss formula and norm sqrt(D). Put P_out=prod_{p|c,p not dividing D}p. For integer A, change b to its inverse u modulo c; then conj(chi(b))=chi(u). Define T_chi(A)=sum_{u mod c,unit}chi(u)e(Au/c). Extend chi0 by zero modulo D. Exact inclusion-exclusion on p|P_out gives
 T_chi(A)=sum_{e|P_out}mu(e) chi0(e) sum_{v mod c/e}chi0(v)e(A v/(c/e)).
Here u=e v on divisibility e|u, e coprime D, and c/e is multiple of D. Primes dividing D already excluded by chi0 zero extension, including when c contains higher powers. This formula includes c squarefree and repeated prime factors; no unitary divisor assumption on D. Put m_e=c/(eD). Group v=r+jD, r mod D, j mod m_e. The j sum is m_e if m_e|A and 0 otherwise. If divisible, remaining primitive Gauss sum is G(A/m_e), abs <=sqrt(D), zero if nonunit argument. Thus
 |T_chi(A)| <= sqrt(D) sum_{e|P_out} m_e 1_{m_e|A}.
Retain this exact divisibility, not an unconditional bound sqrt(c) on every term. No analytic external result used.

G02 Expand Z(b) exactly on original s,s',h,h', k=h s'-h's, A=Nf k inv(ss') mod c (no r1 here, r1 absorbed into b). For k=0 the phase constant and sum of nonprincipal chi on units is zero. For k!=0, m_e|A iff m_e|Nf k since ss' unit mod c. Let m'_e=m_e/gcd(m_e,Nf). This is equivalent to m'_e|k. Fixed h,s' gives nonzero w=h s' with |w|<=2HS; h's is another nonzero integer product in [-2HS,2HS], congruent w mod m'_e. At most 1+4HS/m'_e possible products, each at most tau(|product|) factorizations into signed nonzero h',positive s. Hence total count <=x^eps HS(1+HS/m'_e). If m'_e>4HS, exact nonzero k condition gives count zero, a possible further support cut. All original gcd masks and actual coefficients kept until taking absolute upper bound. No tau(0); no inference that each signed term nonnegative.

G03 Normalize by phi(c), use phi(c)^-1 <=x^eps/c (elementary c/phi(c)<=tau(c)), and combine G01/G02:
 |Zhat(chi)| <=x^eps (HS)/(sqrt D) sum_{e|P_out} e^-1 (1+HS gcd(Nf,m_e) eD/c).
Because gcd(Nf,m_e)<=G_N, sum over at most tau(c) divisors yields
 |Zhat(chi)| <=x^eps HS [D^-1/2 + HS G_N sqrt(D)/c].
No assumption that A is coprime c; G_N explicit. This is source-level estimate for actual Z, not R77 residue beta norm or model coefficient. Uniform for all nonprincipal chi and all original fixed outer parameters; R81 C03 can be better, take min of both when alias-free. The new estimate alone does not improve every high conductor, especially D~c.

G04 Exact elementary special case: if for every e|P_out, c/(eD gcd(Nf,c/(eD)))>4HS, then every k!=0 mode in G01/G02 vanishes and Zhat(chi)=0 (k=0 nonprincipal already zero). This is a legitimate support criterion, but not universally true. For primitive D=c, e=1,m_e=1, so no such vanishing. No claim of actual mode counts or occupied supports.

## M01–M03 sample second moment on each exact conductor

M01 For fixed D|c, all characters induced from G_D, including nonprimitive ones in this upper bound, form a finite set of size phi(D). For original unit r1 mod c in interval R<r1<=2R, let u_D(t) count those with residue t mod D. Character orthogonality gives exact sum_{chi0 mod D}|sum_{r1 unit c}chi0(r1)|²=phi(D) sum_t u_D(t)². Each u_D(t)<=1+R/D, total <=2R on nonempty R>=1/2, so this <=C D R(1+R/D). Restrict to exact primitive conductor D (a nonnegative subfamily). By finite Cauchy and number <=D,
 sum_{cond(chi)=D}|R_chi|<=C D sqrt(R(1+R/D)).
No averaging over c or f, no character large sieve theorem. This improves the R81 trivial per-character count when R grows. For Q_chi the analogous exact residue count with affine step gcd(a,D)=g_D bounds sum_{cond D}|Q_chi|² <=C D Q(1+Q g_D/D): solve equality n1-aq≡t mod D, fibre step D/g_D, count on fixed Iq of length O(Q), unit masks only reduce counts. This also holds for g_D=D; use nonnegative subfamily. All constants absolute from dyadic and interval lengths.

M02 On D not dividing a, original R81 H04 gives |Q_chi|<=x^eps min(Q,sqrt D), |R_chi|<=x^eps min(R,sqrt D). Combine M01 with one sup estimate, or Cauchy across both sample factors. For exact conductor D obtain
 sum |M(chi)| <=x^eps min(
 D sqrt(R(1+R/D)) min(Q,sqrt D),
 D sqrt(Q(1+Q g_D/D)) min(R,sqrt D),
 D sqrt(RQ(1+R/D)(1+Q g_D/D)),
 D min(R,sqrt D) min(Q,sqrt D)).
All sums absolute over characters with exact conductor, potentially chi1 trivial; restricting to residual only improves upper bound. No extra number of characters factor. D|a already paid by R81 and not needed in M02.

M03 Combine G03 with FIRST bound of M02 (using min(Q,sqrt D)<=sqrt D), and normalize per fixed outer block by RQ S². Obtain explicit relative contribution
 B_D <= x^eps (H/S) sqrt(1+R/D) [D/(Q sqrt R)+ HS G_N D²/(c Q sqrt R)].
Each term checked algebraically: D^1.5*sqrt R times D^-0.5 gives D sqrt R; times HS G_N sqrt D/c gives HS G_N D² sqrt R/c. All factors are actual lengths. Sum over conductor divisors costs tau(c)<=x^eps, not length of real conductor interval. On D>=R, sqrt(1+R/D)<=sqrt2; choose a fixed strict scalar budget margin as next step. On D<R use exact M03 or other bounds M02/R81, no unsupported global simplification.

## P01–P03 enlarged sufficient conductor region and numerical example

P01 Define L_new=min(Q sqrt R, sqrt(c Q sqrt R/(HS G_N))) * x^(2sigma). For every residual D with R<=D<=L_new and D not dividing a, M03 gives bracket first term <=x^(2sigma), second <=x^(4sigma). Using H/S<=x^(-9sigma+eps), normalized gain at least x^(-5sigma+eps) after constants. Summation over all such D|c and original outer tuples O(F U R S) with dFQ<=C U yields <=x^(-5sigma+eps) W*/d. If L_new<R interval empty. Retain R81 low-cond and D|a cuts separately; to avoid overlap only apply new cut outside R81 paid set. This is an absolute upper bound on this entire new region, independent of factorization of N. Other independent R71/R79 alias and original phase budgets remain required for total return.

P02 Representative R71-compatible continuous scale with u=.3,Tmod=.598,d_gap=2sigma,e_gap=sigma, b_S=.196+13sigma, a_Q=.3-2sigma, log_x R=.102-11sigma, C* exponent=.598+2sigma. H<=x^eps S, G_N<x^(4sigma), actual c>=C*. Thus Q sqrt R exponent=.351-7.5sigma. Second threshold sqrt(c Q sqrt R/(HS G_N)) exponent >= .2785-17.75sigma-eps/2 (compute: .598+2sigma+.351-7.5sigma - .392-26sigma -4sigma, divided by2). With sigma<=5e-7 and eps sufficiently small, L_new>=x^.27 eventually. R exponent <=.102, old L exponent=.201-6.5sigma+2sigma=.201-4.5sigma. Hence the combined paid region covers all nonprincipal conductors D<=x^.27 on this particular scale class (old cut covers D<R), rather than old approx .201. Fixed constants in H and C absorbed by strict .0085 room, no assertion any actual occupied discrete row has these exact exponents. At D~c exponent .598, M03 still much larger than target; no universal high-conductor payment.

P03 For general actual R71 endpoints, evaluate literal L_new and R81 cutoff on each real block. No global guarantee L_new exceeds old cutoff or R. If not, keep original paid sets only. All new scalar gates use actual H,G_N,c and actual R,Q, not assumed maximal sizes. May use second/third alternatives M02 with G03 for other geometries, but no additional paid claim without checking inequality. This avoids confusing a representative exponent with all-word geometry.

## R01–R02 exact remaining obligation and return

R01 Remaining centered modes chi1 nontrivial, D not dividing a, D>old cutoff, and outside R<=D<=L_new (and any exact vanishing G04). Need absolute bound of FULL signed joint sum over original fixed outer tuples of M(chi)Zhat(chi) by C(W*/d)x^-2sigma with selectable reserve. This is UNPROVED. Do not assume that multiplying Gauss cancellation on Zhat by sample second moments proves complete high-conductor estimate: explicit alias term HS G_N sqrt D/c grows relative to D^-1/2, and conductor count is too large near c. No new external theorem or hypothesis inserted.

R02 Add R80 main, R81 low and step-dividing payment, P01 and prior disjoint positive outer cuts. If R01 established, original R73 square factor yields Wbare<=x^eps U²/(dQ)x^-sigma, sufficient after original 5kappa phase loss for E3/E2 on R71 endpoint class. Original F041 all four NumericGates remain unchanged, new route not an inhabitant of original LegalPartition. General actual word geometry, P57/P01/P62 full consumer coverage, F041 eight actual source-to-Lean proof terms and P43 source/receipt remain open. 13 local nodes S01,G01–04,M01–03,P01–03,R01–02. No actual row census, no Lean edit or compile. construction_ready=false.
