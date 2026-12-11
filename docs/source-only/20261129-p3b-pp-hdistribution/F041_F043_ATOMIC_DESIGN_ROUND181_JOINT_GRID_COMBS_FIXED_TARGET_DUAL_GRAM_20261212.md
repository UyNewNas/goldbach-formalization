# R181 — joint shifted-grid combs and fixed-target long-variable dual Gram

Baseline 85ec79ecd31a297d7b7741c165628e1fd4991668 (R180), R179/R178/R177/R175/R174/R168/R150/R142. Branch compare identical. DESIGN ONLY. Frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs unchanged. No new external theorem or axiom, Lean edit or acceptance.

## A01 Joint grid selection centered at the true individual real shifts

Retain the actual R175–R180 primitive common-slot carrier ell=p*q, distinct odd slot primes, b,b'~D, b!=b', gcd(bb',ell)=gcd(a0*e,bb'*ell)=1, fixed original outer data and xi, common physical nonzero unit rectangle of sizes O(K),O(Y). The local exact decomposition is R177 U_p=C_p^0+L_p+J_p, with the R178 physical-unit extension J_p^* and bounded separated original b coefficients. Keep the true phases theta_b=-X*xi/(b*ell), phi_b=Nf/(b*ell*C_source*xi). The normalized b-only pair lanes have actual frequencies alpha=theta_b-theta_b'+A0/Q0, omega=phi_b-phi_b'+B0/Q0 (mod 1), Q0=bb'/g, g=gcd(b,b'), n0=bb'/g^2>1, and coefficient <=C/D. R149/R174 give A0*B0=c0 mod n0 with c0 unit and lane multiplicity <=g for each pair of frequency numerators.

For h|ell, h>1, and widths 0<W_i<=1/(4h), select any actual subset of lanes satisfying BOTH
 ||h*(alpha-(theta_b-theta_b'))||<=h W1,
 ||h*(omega-(phi_b-phi_b'))||<=h W2.
This is a union of h^2 small frequency rectangles, centered at the ACTUAL pair-dependent real shifts plus the h-grid. It is not a comb centered at zero in the actual physical frequency variables; in particular it does not assert every physical near-resonance is selected. The selection depends on the pair and fixed outer parameters but is independent of physical k,y. Keep the actual real phases in each selected lane's exponential when estimating it.

Since gcd(h,Q0)=1, multiplying A0 and B0 by h is bijective on the genuine modular grid. Take centered integer representatives A',B' of h*A0,h*B0 modulo Q0. They satisfy |A'|<=Q0*h*W1, |B'|<=Q0*h*W2 and A'B'=h^2*c0 mod n0. The product is nonzero, since n0>1 and its residue is a unit. Its possible integer values in this one residue class number at most C(1+Q0^2*h^2 W1 W2/n0)=C(1+bb'*h^2 W1 W2). The elementary signed divisor count for each nonzero product is x^eps on the actual polynomial scales. By the same actual lane multiplicity <=g, the number of selected lanes is at most
 x^eps g [1+D^2 h^2 W1 W2].
This joint count is much smaller than an unrestricted product of two grid counts, and does not require any upper bound on X+Z. The reason is the exact pair-dependent center choice, not discarding or rounding the actual phases. If the comb is centered at arbitrary actual frequencies instead, extra center terms must be included; R174's caution remains in force. The estimate is valid on arbitrary actual subsets of pairs, including the far-small-gcd sectors left after R180.

## A02 Apply the joint count to the true mixed and double residual components

For C_p^0 J_q, choose h=q. Its extension to the full common physical rectangle is C_p^0 M_p J_q^*, where M_p is the p-unit mask. R178 gives normalized double Fourier sup O(1/q) for J_q^*, and M_p has normalized Fourier L1 O(1). Hence for each actual lane the absolute value of its SIGNED rectangle contribution, excluding the constant C_p^0 and original b coefficient, is
 <= C (K+q)(Y+q) log^2(2ell)/q
uniformly in both actual real phases, by the R175 two-coordinate geometric completion. This bound is for the common rectangle with physical unit masks included; no arbitrary b-dependent physical mask is inserted. R178's actual weighted count sum_{b!=b'} g |C_p^0| <=x^eps D^2/p uses the true p-shared parameter count and |C_p^0|<=C(1_equal_p+1/p). Apply A01 to the SAME pairs and lanes, their actual coefficient <=C/D, then normalize by D^2 K Y. Obtain
 |E_mix_comb| <= x^eps (K+q)(Y+q)/(KY D ell) [1+D^2 q^2 W1 W2].
The symmetric mixed term follows by interchanging p,q, without changing the physical coordinate roles.

For J_p J_q choose h=ell. The physical-unit extension is J_p^* J_q^*, with normalized double Fourier sup O(1/ell) by R178 and CRT. Apply the same exact geometric completion on modulus ell to each selected lane, and the actual unrestricted gcd-weight count sum g<=x^eps D^2. Obtain
 |E_double_comb| <= x^eps (K+ell)(Y+ell)/(KY D ell) [1+D^2 ell^2 W1 W2].
The common phase-centered comb and both bounds can be used on the unremoved sectors of R179/R180 by first partitioning physical pairs, then partitioning the frequency lanes; overlap of the selected regions is not counted twice. No arbitrary pair-dependent physical mask is licensed for these signed completions.

At nominal D=.401955995, p=q=.196084005, ell=.392168010, K=.196184005 or .216184005, Y=.392124005 (exponents relative to x), take W1=W2=x^(-.40) for either mixed term. The padding is bounded and the bracket exponent <=.396080000. Hence local energy saving .398044005 exceeds the diagnostic .382286005 by .015758000. For the double residual use W1=W2=x^(-.70); bracket exponent .188248010 and short-K padding .196028010 give saving .409847985, reserve .027561980; long K improves by .02. These examples use actual pair-centered combs, not a statement about the number of lanes occupying them or a coverage percentage. One can choose unequal widths with the same product gate as long as both satisfy A01's width restrictions. The remaining dense complementary lanes still require a real signed estimate; arbitrary frequency-center coverage by triangle loses the saving. All outer scale and original W4/G3/A10/A14/A19/A21 transport remain to be checked. No full formula closure.

## B01 Direct fixed-target dual Gram of actual primitive long-variable rows

Retain R168/R176/R180 actual Full87 cluster, N=2^D0>4, actual high rank r=27409..32768, squarefree d in Q<=d<2Q, Q<=N^.5978, literal bounded w(d)=d*lambda_d, all cluster primes odd and bounded reciprocal mass at each fixed rank. One may restrict to R179's good whole-conductor subset (previous bad-conductor payment once); the following new estimate does not require the high-order hypothesis.

On one actual R176 Abel prefix rectangle in the rough multilinear expansion, group the actual prime factors into a short product x<=A and remaining long product y<=B, with A B<=C N and positive integer supports. A,B include the fixed dyadic upper endpoint constants. Let a_x,b_y be the exact grouped polynomial coefficients, retaining the original labels and independent prime restrictions. As R173/R176, their squared coefficient energies E_a,E_b are O(V_A),O(V_B) for actual grouped rectangle volumes V_A,V_B, by bounded labelled prime factorizations. V_A V_B<=C N. The same argument holds for other exact product boxes with their own verified coefficient energy bounds (do not assert those bounds for an unspecified sector). In the rough sector R172's repeat payment and R176's exact bounded-variation transfer remain in force. The primitive discrepancy is exactly
 E = sum_{d~Q} w(d) sum_{x<=A,y<=B} a_x b_y T_d(x,y),
 T_d(x,y)=1/phi(d) sum_{chi primitive} chi(x*y) conj(chi(N)).
No auxiliary target averaging is introduced.

Work directly in the physical long integer variable y, with rows R_{d,x}(y)=T_d(x,y), x unit mod d. The local row T_p(x,y)=1_{y=N*inv(x) mod p}-1_{p does not divide y}/(p-1) is the exact R167 primitive kernel; for nonunit x the row vanishes. Extend b_y by zero to the full integer interval 1<=y<=B. For c_{d,x}=w(d)*a_x, Cauchy gives
 |E|^2 <= E_b * sum_{y<=B} |sum_{d,x} c_{d,x} R_{d,x}(y)|^2
 = E_b * sum_{d,x,d',x'} c_{d,x} conj(c_{d',x'}) G_{(d,x),(d',x')},
where G=sum_{y<=B} R_{d,x}(y) conj(R_{d',x'}(y)). The kernel is real. The row-index coefficient squared norm is <=C Q E_a by the actual shell reciprocal mass. This dual Gram is a different square from R150's primal square of per-d discrepancies; a previously paid primal pair sector cannot simply be removed from this dual Gram.

## B02 True local overlap arithmetic and complete-period cancellation

For any actual row pair let g=gcd(d,d'), g_=gcd(g,x-x'), interpreting gcd(g,0)=g, and g_ne=g/g_=. All primes of g are common actual cluster primes, and both x and x' are units there. At an exclusive prime p (divides exactly one conductor), bound the absolute local row by 1_{y=r_p}+1/(p-1), where r_p=N/x or N/x' in the unit group. At a common prime with p|g_= the target residues coincide, and the absolute local product is bounded by 1_{y=r_p}+1/(p-1)^2. At a common prime p|g_ne they are DISTINCT since N is a unit, so the absolute product is bounded by
 (1_{y=r_p}+1_{y=r'_p})/(p-1)+1/(p-1)^2.
This uses the impossibility of two simultaneous hits in the same residue, not an assumed independence of primitive phases. Expand these positive polynomials. Every choice of a hit indicator at a set of distinct primes forces one CRT residue modulo their product. Count actual integers y<=B in that residue by B/l+1. The sum of absolute coefficients of the expansion is <=C_r/g_ne (r fixed); its complete normalized mean is <=C_r*g_=/(dd'), by the product of the elementary local averages (exclusive and shared-equal O(1/p), shared-unequal O(1/p^2)). Consequently the actual row Gram obeys
 |G| <= C_r [B*g_=/(dd') + 1/g_ne].
No divisor subpower depending on B or x is needed here; the constants depend on fixed maximal rank.

There is an additional exact signed fact. For d!=d', some prime divides exactly one conductor, and the exact T_p row there has complete mean zero. By CRT the signed product over a complete lcm(d,d') period has mean zero. On an arbitrary interval, expand the actual signed local rows/products rather than the positive polynomials. For an exclusive prime write 1_hit-(1-1_{y=0})/(p-1), coefficient L1 O(1). For a common prime with distinct targets expand product: the double hit vanishes, the single hit times the unit mask is the hit itself, and the remaining unit-mask square is the unit mask. Thus signed expansion has L1 O(1/p); common equal-target product has L1 O(1). CRT interval counting with exact main length/l and O(1) error gives for d!=d'
 |G|<= C_r/g_ne.
For d=d' the preceding B*g_=/(dd')+1/g_ne bound applies, with exact local signed mean obtainable by orthogonality. These statements include the actual target N in both rows, retain every local conductor prime and the original coprime extension by zero. No new Kloosterman or prime distribution input.

## B03 Payment of the complete large-common-divisor dual sector

Fix G0>=1 and let G_large be the Hermitian matrix of the same actual Gram with entries selected by gcd(d,d')>=G0. This selection is independent of y and symmetric; do not assert it is positive semidefinite. We bound its operator norm by the absolute row sum. For fixed d and any divisor g|d, the number of actual d'~Q with gcd(d,d')=g is <=C_r Q/g, because the total reciprocal mass of the rank-(r-rank(g)) extensions is bounded by the actual cluster reciprocal symmetric polynomial. Coprimality/distinctness restrictions only reduce this positive count. All possible g|d number <=2^r, a fixed constant.

For x'=x the first B*g_=/ (dd') term sums to <=C_r B/Q, and the second term (g_ne=1) sums to <=C_r Q/G0. For x'!=x, the elementary nonzero multiple count yields
 sum_{1<=x'<=A,x'!=x} gcd(g,x-x') <= C A*tau(g),
because gcd(g,v)=sum_{l|g,l|v} phi(l) and there are O(A/l) nonzero multiples in the signed difference interval, with no plus one. Applying the B02 two-term bound and actual d' extension count gives row sum <=C_r[AB/(Q G0)+A Q/G0^2] for these terms. (Using signed mean cancellation for d!=d' can sharpen the first term; the stated conservative envelope suffices.) Thus
 ||G_large||_{op} <= C_r [B/Q+Q/G0+AB/(Q G0)+A Q/G0^2].
By finite Schur, this also bounds the absolute value of the signed quadratic form on the actual coefficient vector, divided by its squared norm. In the actual Cauchy inequality B01, the selected large-overlap contribution therefore has envelope
 E_b * |c^*G_large c|
 <= C_r V_A V_B Q [B/Q+Q/G0+AB/(Q G0)+A Q/G0^2].
This is an upper bound for an ADDITIVE SECTOR OF THE DUAL CAUCHY SQUARE, not a bound on a separately defined original discrepancy, and not an independent saving to multiply by R180's Gram bound.

For any A between N^gamma and C N^.22 with fixed gamma>0, AB<=C N, V_A V_B<=C N and highest Q<=N^.5978, take G0=N^.21. Dividing the selected square envelope by N^2, the four factors have respective bounds O(N^-gamma), O(N^(-.0144)), O(N^(-.21)), O(N^(-.0044)), from B/N, Q^2/(N G0), AB/(N G0), A Q^2/(N G0^2). Thus this entire selected dual Gram contribution, including the full same-conductor block, is power-small relative to N^2, uniformly on the specified actual rectangles. A sufficient generic exponent condition with A<=N^alpha, Q<=N^zeta and G0=N^g0 is g0>max(0,2zeta-1,(alpha+2zeta-1)/2), with strict reserve and A>=N^gamma. The nominal example is a proof-design gate, not a claim all actual rough groups have A in that range. For actual prefix rectangles with short grouped supports use the actual coefficient energy, not replacement of a tiny prefix volume by a large one as a relative-volume assertion. Absolute O(N^(2-delta)) estimates are uniform on the parent dyadic box and transfer through the bounded measure of R176, after the entire dual square is paid. The remaining small-overlap sector is not paid.

## B04 Exact remaining fixed-target obligation and failure of the naive completion

After B03, the real outstanding quadratic form is the small-gcd sector of the original G (or any further exact partition of it), with d!=d' when G0<=Q. Its full-period signed mean is zero by B02. In particular the coprime-conductor subcase has the exact product of two disjoint primitive row kernels, but the interval y<=B is incomplete modulo dd'~Q^2. The available elementary interval remainder is only O(1) per row pair; the row index count can be O(Q A). Triangle/Schur on this envelope gives normalized square bound of scale A Q^2/N, up to constants, which is as large as N^.4156 in the nominal A=N^.22, Q=N^.5978 example. This is an insufficiency of that bound, not a lower bound on the true correlation. A valid next estimate must exploit the signed incomplete CRT remainder in the actual simultaneous x,x',d,d' average, or avoid this Cauchy square. The true target phase is retained exactly throughout; no auxiliary N^j averaging, no division by number of translates, and no replacement of actual prime coefficients by arbitrary random signs. Other rough groups, nontrivial smooth-radical sectors, mixed terms and original nonclustered consumers remain separate obligations. No additional complete high rank paid.

## Status

A01-A02: exact jointly selected pair-centered frequency combs on the true inverse graph, with local payment-quality bounds for both mixed and double residual components on nominal scales, retaining real shifts. B01-B03: direct fixed-target long-variable dual Gram, true local overlap bound and exact distinct-conductor complete-period mean zero, entire large-overlap dual sector paid on explicit actual short-group scale gate. B04: small-gcd incomplete CRT correlation remains open. Neither complete F041 W4/G3/A10/A14/A19/A21 nor F043 high ranks/nonclustered/P01/P13/P57/P62 closed. Complete paid Full87 rank count remains 27408/32768. No new external theorem or axiom, Lean edits, compilation, independent kernel replay or accepted formula. construction_ready=false.
