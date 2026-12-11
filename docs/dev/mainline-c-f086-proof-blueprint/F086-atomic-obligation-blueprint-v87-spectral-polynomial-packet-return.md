# F086 V87 — exact regular/exceptional spectral polynomial return and packet accounting
DESIGN ONLY. Baseline V86 4575f4f672810a698b66d53df7e984d3426ae401. S1 E=false ALL16 H248 n48 B48 K0, native high-only receiver unchanged. No Lean changes/build, no numerical replay, no new external assumption. Read frozen paper/release-20261106/en/analytic-appendix.tex lines 705–1059, ana:spectral-polynomial, ana:regular-norm, ana:regular-large-sieve, ana:exceptional-fixed, ana:exceptional-average, ana:packet-coefficient, ana:returned-polynomial, ana:ratio-table. This round derives the spectral polynomial algebra from the precise frozen spectral norm suppliers, and isolates their normalization/analytic binding; does NOT prove these suppliers or actual F041. No need for the optional V52 above-cap MAASS_PACKET_181 for the native root cap <=153/256.

## 1. Exact parameters and packet support
R87-01 Let a=|mathfrak a|>0, v=7/32, Y,Z,P,C,D positive dyadic scales, actual nonempty P>=1/2, Z>=1/2, y~Y,z~Z,m~P. Set T0=a P Y/C², h=Y0=4pi sqrt(T0/Z), L=Y/nu, A=a nu, nu|a^infty. Restrict n~L to n positive and gcd(n,a)=1. Define beta_nu(n,z)=1_(n,a)=1 beta(nu n,z)e(-n/z), norm M_nu²=sum_z,n |beta_nu(n,z)|². Source B_nu²=sum_z,n |beta(nu n,z)|² (possibly larger); M_nu²<=B_nu². For each positive integer y, unique split y=nu*n, with nu product of all powers of primes dividing a in y, gcd(n,a)=1. Hence sum_nu M_nu² = B² (or <= after additional masks) by exact disjoint partition, NOT by summing unmasked B_nu². This gives a sharper legal exceptional accounting. Sign y handled by separate positive block as original. If packet operation produces extra smooth Fourier phases or unit masks, same inequality applies term by term; do not assert equality for unrelated different packets or modes.
R87-02 number of nonempty nu is x^o(1) uniformly for a,Y polynomially bounded in x. For any fixed eta>0, Rankin bound #nu<=2Y <=(2Y)^eta prod_(p|a)(1-p^-eta)^-1. For 0<eta<1 split p<=log x, sum p^-eta <=sum_(2<=k<=log x) k^-eta=O_eta((log x)^(1-eta)); p>log x, count <=log a/loglog x=O(log x/loglog x), same bound. log Euler product=O_eta((log x)^(1-eta))=o(log x). Choose eta after desired power and polynomial scale bound. Thus Cauchy over packet amplitudes costs x^epsilon, not number of all divisors of a^infty. Nonempty L>=1/2 (dyadic interval intersects n>=1), handle n=1 explicitly. No new smooth-number theorem required.

## 2. Exact regular shell return
R87-03 The positive direct-sum spectral norm is EXACTLY the manuscript Maass/holomorphic/continuous norm; no weights moved between measures. Conditional on registered regular-large-sieve, packet cost A^(v/2) and literal cusp/Kuznetsov conversion, the cumulative n norm at each z is <=x^epsilon (T²+L/Z) M_(nu,z)², and m norm <=x^epsilon (T²+P/Z) P, times T^epsilon if unbounded T. This uses common m interval I and phase omega; m coefficient absolute value one. The conversion must supply normalization O(C sqrt Z) from separated c-sum to positive spectral bilinear (the exact normalization is still a source-binding task, not a new independent theorem assumed true); it is the prefactor required by the frozen P0 polynomial. With cusp conversion giving sum_c S/c at level z and factor sqrt z, smooth c weight supplies C, but verify the exact signed formula before using. No packet eigenvalue assumed equal across oldform dilations.
R87-04 let T*=max(1,2h), D_h=(1+|log h|)/(1+h). On central shell <=T*, Cauchy in actual positive measure gives <=x^epsilon D_h sqrt((1+h²+L/Z)(1+h²+P/Z))*sqrt P*M_(nu,z). On shell 2^j T*<|t|<=2^(j+1)T*, product of square-root cumulative norms <=x^epsilon 2^((2+epsilon)(j+1)) sqrt((T*²+L/Z)(T*²+P/Z))*sqrt P*M. Bessel bound |t|^-5/2+h|t|^-3 then gives factors T*^-5/2 2^(-j(1/2-epsilon)) and h T*^-3 2^(-j(1-epsilon)), both summable if epsilon<1/4. Since T*^-5/2+h T*^-3<=O(1/(1+h))<=O(D_h), total same central form. Any T*^epsilon absorbed into x^epsilon because h polynomially bounded. |log h|=O(log x) for positive polynomial lower/upper scales, absorb fixed log loss. This proves the explicit shell integration with no unbounded-height x^epsilon mistake.
R87-05 sum z by Cauchy: sum_z M_(nu,z)<=O(sqrt Z) M_nu. Square the resulting regular bound including conversion C sqrt Z and packet A^(v/2):
 <=x^epsilon A^v C² Z² P/(1+h²) * (1+h²+L/Z)(1+h²+P/Z)*M_nu²
 =x^epsilon A^v C² P/(1+h²)*(Z+Zh²+L)(Z+Zh²+P)*M_nu².
Since Zh²=16pi² T0, compare positive factors up to absolute constants to
 P0 A^v (L+Z+T0)(P+Z+T0)M_nu²,
 P0=C² P Z/(Z+T0).
Use R87-02 to sum packet amplitudes, replace M_nu by B_nu ONLY here. This gives exactly regular term in ana:spectral-polynomial, conditional on the stated original analytic normalization.

## 3. Exceptional split: algebra of packet cancellation
R87-06 Put X0=1+Z/L=(L+Z)/L, X=1/h. For tau in [0,v],
 1+X^tau <=2 (1+X/sqrt(X0))^tau X0^(tau/2).
Proof X0>=1, 1+X/sqrt(X0) >=max(1,X/sqrt(X0)), multiply by X0^(tau/2). Set W=(1+X/sqrt(X0))². Fixed-level exceptional n weight X0^tau is permitted since X0<=2 max(1,Z/L). Common m level-average permitted weight is comparable to W0=(P+Z)²/P, because max(P,Z²/P)<=W0<=4 max(P,Z²/P). Extend by factor max(1,W/W0)^v<=1+(W/W0)^v using tau<=v, with constant for comparable weights. Thus squared weighted norm of m array over actual levels and exceptional entries <=x^epsilon P(P+Z)[1+(P W/(P+Z)²)^v]. Same m interval and phase at ALL levels is mandatory; a level-dependent interval/phase cannot be used here. Fixed n norm summed over levels <=x^epsilon(1+L/Z) M_nu². Exact use of common level Cauchy is across the same positive exceptional measure after weighting; no extra sqrt Z factor after using the level-average m norm.

R87-07 the needed Bessel exceptional envelope for the return is
 |H_exc(tau)| <= x^epsilon (1+h)^-1 (1+h^-tau), 0<=tau<=v.
This must be matched to the frozen Pascadi Lemma D and actual compact test functions, not inferred from regular real-height bounds. For h<=1 the usual small-argument factor is 1+h^-tau; for h>=1 the required large-argument decay is h^-1 (the original regular expression needs it, or a stronger bound). This round leaves that precise exceptional Bessel/cusp binding explicitly OPEN. Conditional on this exact original envelope, use R87-06, the actual C sqrt Z conversion and packet A^(v/2). Square:
 <=x^epsilon A^v C²/(1+h²) * P (L+Z)(P+Z) [1+(P W/(P+Z)²)^v] M_nu².
Since (1+t)^2<=2(1+t²), W<=2(1+X²/X0). For 0<=v<=1, (b+c)^v<=b^v+c^v (or constant-factor comparison). As P/(P+Z)²<=2 for P>=1/2, the constant part is absorbed in the regular expression. The only new term is bounded by
 x^epsilon P0 A^v (L+Z)(P+Z) [P X²/(X0(P+Z)²)]^v M_nu².
Now the EXACT cancellation:
 A P X²/X0
 = (a nu) P * (C² Z/(16pi² a P Y)) * L/(L+Z)
 = C² Z/(16pi² (L+Z)),
 because nu L=Y.
Hence the term is
 <=x^epsilon P0 (C² Z)^v (L+Z)^(1-v) (P+Z)^(1-2v) M_nu².
No extra a^v or nu^v remains. This equality is the key exceptional arithmetic return. Only replace L by Y after cancellation, justified by nu>=1 and 1-v>=0. Use R87-01 and R87-02 to sum this term over packets: <=x^epsilon P0(C² Z)^v(Y+Z)^(1-v)(P+Z)^(1-2v)B². The m factor has no nu dependence beyond weighting X0, which is permitted uniformly; Cauchy over packet count still subpower. Do NOT multiply by sum B_nu² as if they were a partition. This is a complete nonnegative algebraic derivation of the exceptional term conditional on the precise frozen norm and transform inputs.

## 4. Restore Poisson factor and monotone polynomial
R87-08 Let A1=L+Z, A2=P+Z, T=T0. Exact identity
 (A1 A2+ZT)(Z+T)-Z(A1+T)(A2+T)=T LP>=0.
Hence multiply regular P0 by (D/C)², use P<=C/D (actual x^epsilon padding handled as original):
 D² P Z/(Z+T)*(A1+T)(A2+T)
 <=D² P[(L+Z)(P+Z)+ZT]
 <= C(L+Z)(C+DZ)+ a Y Z.
For last term D² P Z T = aYZ (DP/C)² <=aYZ.
R87-09 exceptional contribution after Poisson prefactor:
 D² P Z/(Z+T)*(C² Z)^v(Y+Z)^(1-v)(P+Z)^(1-2v)
 <= C(CD sqrt Z)^(2v)(Y+Z)^(1-v)(C+DZ)^(1-2v),
 since Z/(Z+T)<=1, P<=C/D, 1-2v>=0. Add zero Fourier contribution D² YZ B². This gives exactly ana:returned-polynomial. Each coefficient is nondecreasing in Y,Z,C,D; use only after actual nonempty dyadic interval estimates. Actual cutoff P<=x^epsilon C/D pays a fixed extra x^O(epsilon) since all displayed exponents bounded. No phantom P<1 block.
R87-10 at original scale substitutions D*=UR,C*=URS,Z*=S²,Y*=U R² S³/V, D0=Y*/Z*<1, D* Z*>=C*, D*²<x, C*D*Z*=x Y*. Thus regular bracket <=O((C*D*Z*+aY*)Z*) for every nu>=1, use B_nu²<=x^epsilon(HS)²F/nu; sum nu^(v-1) via original Euler product. Exceptional bracket <=O(C*^(1+2v)D*Z*^(2-2v)), by Y*<=Z*, C*+D*Z*<=2D*Z*. Zero freq D*²Y*Z*. Multiplying by Q/(U³V²) yields respectively D1, (a/x)D1, D2 and QR^4 S^5/V³<=D1 because D*²/(x a^v)<=1. The double Cauchy fourth-root factor in ana:ratio-table is unchanged. Original D0/D1/D2 strict margins pay 5kappa and all selectable losses. This is a conditional algebraic return, not a proof of the literal off-diagonal bound.

## 5. Remaining atomic input boundaries
S87-A: exact original cusp-conversion (including C sqrt Z prefactor, phase and sign) and normalized packet transfer across oldform dilations, positive measures and height independence; no pointwise eigenvalue transfer asserted.
S87-B: original fixed-level regular + exceptional norms and common-interval level-average exceptional norm at the correct cusp, all actual scales (including n=1); recorded original classical theorem interfaces, not new assumptions.
S87-C: actual compact separation with common m interval/phase and summable derivatives; bind precise exceptional Bessel envelope R87-07 and regular shell bounds to registered source Lemma D. This is an unresolved normalization/analytic edge, not a new axiom.
S87-D: actual W4 -> beta norm insertion, principal/clean-set/E1 and final signed restoration of original high family; do not conflate abstract spectral polynomial with F041/F043 acceptance.
The original paper states these spectral inputs and claimed polynomial; R87-01–10 supplies missing explicit algebra and packet accounting, not an independent verification of the cited spectral results. No external source inspection of Pascadi Lemma D or normalized cusp/packet proof in this round. All four native F086 terminal inputs I–IV remain OPEN. No formal code or kernel acceptance. design_complete=false; construction_ready=false; kernel_accepted=false.
