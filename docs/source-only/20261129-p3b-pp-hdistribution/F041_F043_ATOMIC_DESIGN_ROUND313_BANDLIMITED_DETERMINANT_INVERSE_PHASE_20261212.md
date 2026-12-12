# R313 — bandlimited determinant dispersion and payment of large additive cofactors
Baseline R312 425e729366524601c87b1ad215b569a62c8e477d. DESIGN ONLY. Frozen 1106, S1/S2, original eight ClassicalInputs, actual alpha/beta, signed Full87 W/rho/keep/tag, owner, original physical cuts unchanged. No production edits, new external input, compilation/kernel or formula closure.

## A01 Strict F041 cut
No actual new same-family spectral supplier found this round. Preserve R309 literal geometry identification and R310–312 exact remaining ClassicalInputs contract. No independent F041 source read or new estimate this round, no new spectrum existence/eigenrelation premise, no repeated geometry or diagonal lemma. F041 OPEN. This round focuses mathematical work on F043.

## B01 Return to the exact original signed band with actual alpha coprime N
Re-read actual P3BActualTaggedHighConductorFinite ac34da1ecacef5daf9b31ce3bf4b0bfc8d7ee030, P3BActualMediumRoleProfile f95e5de6e952e121bd1eb377fd9a5cf06a7c2a9c, R312 d08cbc4d775b98f4c2c21038e32d7aa316eab62a. Original R298 band S_D=sum_(D<f<=2D) w_f sum_(u,v) alpha(u) beta(v) K_f(uv), f restricted to original squarefree coprime N and f>H*,f<=Q<=N^.6, |w_f|<=log^C N, same actual W_eff and physical gates. Actual U,V>=N^a, UV<=CN, U<=N^.335, |alpha|<=1, betaEnergy<=V log^C N, original roleCarrier u>1 (nonunit actual medium dyadic role).
Use R312 original signed-sum payment of uv=N and gcd(uv,N)>1 via actual roughness of both factors. Replace alpha by alpha0=alpha*1_(gcd(u,N)=1), beta by beta0 likewise. No invocation of SW on the filtered coefficients. Since u>1, gcd(u,N)=1 implies uv!=N for EVERY integer v, even after enlarging v beyond actual rough support. Thus no n=N spike in the subsequent Cauchy majorant. This is an ALTERNATIVE sufficient variance route to R312 restricted-support affine switching, not an identity of the two variances. Write
 F(v)=sum_f w_f sum_u alpha0(u) K_f(uv)
 defined for every integer v by finite periodic kernel. On original beta0 support S_reduced=sum_v beta0(v) F(v). Cauchy gives |S_reduced|²<=betaEnergy sum_(1<=v<=V)|F(v)|². Use a bandlimited nonnegative majorant to bound this last norm, without applying R312 full shifted-gcd pruning to the enlarged support.

## B02 Exact bandlimited positive majorant
Let e(t)=exp(2 pi i t), sinc(t)=sin(pi t)/(pi t), sinc(0)=1. Put psi(t)=(pi²/4)*sinc(t/2)². It is nonnegative and >=1 for |t|<=1 by concavity of sin on [0,pi/2]. It is integrable with O((1+|t|)^-2) decay, and under Fourier transform hat psi(xi)=integral psi(t)e(-xi t)dt it has exact triangular transform (pi²/2)(1-2|xi|)_+ (derive by convolving the two unit interval indicators and scaling, or direct inversion of the triangle). Therefore
 G_V(theta)=sum_(v in Z) psi(v/V)e(v theta)
 = (pi²/2) V sum_(r in Z) (1-2V|theta-r|)_+.
 This exact identity also follows by periodizing the triangular function on RHS: its Fourier coefficients are psi(v/V) by elementary inversion, absolutely summable for fixed V. No analytic external theorem beyond elementary Fourier inversion needed. V>=N^a>=2 eventually. G_V(theta)=0 unless ||theta||<1/(2V); |G_V|<=C V. At boundary equal to 1/(2V) it is zero. The nonnegative weighted variance T_psi=sum_(v in Z) psi(v/V)|F(v)|² bounds the original prefix norm above. No tail estimate or approximate removal of the sharp original v interval: this is a legitimate positive majorant AFTER original Cauchy. The tails/negative integers in T_psi are auxiliary only. We do not apply original alpha/beta arithmetic moment estimates to such v.

## B03 Exact additive coefficients and energy
R304 actual Fourier transform of K_f at primitive a mod f, for f squarefree coprime N:
 hat K_f(a)=prod_(p|f) (e(-a N inverse(f/p) /p)+1/(p-1)), zero if gcd(a,f)>1. Define
 Z_(f,a)= (w_f/f) sum_(u:(u,f)=1) alpha0(u) hat K_f(a inverse(u) mod f).
 Then F(v)=sum_(f,a primitive) Z_(f,a)e(av/f), exactly (multiplication by u is a permutation on residues; nonunit u gives K_f(uv)=0). Distinct reduced fractions form a finite set T, no repeated frequency. Actual energy:
 E=sum_(f,a primitive)|Z_(f,a)|²
 = sum_f |w_f|²/f * sum_(u,u' units mod f) alpha0(u) conj(alpha0(u')) R_f(u,u'),
 R_f(u,u')=sum_(v mod f) K_f(uv) K_f(u'v).
 By R306 exact local signed correlation R_p=1_(u=u' mod p)-1/(p-1), and R306 bound sum_(u,u')|R_f|<=U+C(U²/f)tau(f)log² N<=C U (since f>=sqrt(N)/log^C N and U<=N^.335). Parseval on full f residues above exact, nonprimitive Fourier zero. Thus E<= C U log^C N using sum_(D<f<=2D) 1/f=O(1). This energy bound does not need beta roughness outside original support and does not use S05 or new large sieve.

## B04 Exact determinant support, and pay small determinants
The bandlimited variance is exactly
 T_psi=sum_(f,a;g,b primitive) Z_(f,a) conj(Z_(g,b)) G_V(a/f-b/g).
 For every contributing pair there is unique r in Z with signed determinant j=ag-bf-rfg and |j|<fg/(2V)<=2D²/V. j=0 iff same reduced fraction, so additive diagonal costs <=C V E. For fixed row (f,a) and fixed integer j, the necessary congruence a g=j mod f determines g modulo f uniquely since gcd(a,f)=1. On D<g<=2D, length D<f, at most one integer g (allow bound 2 for endpoints). For fixed g, b mod g uniquely determined by j, then r fixed. Hence for each row the number of pairs with |j|<=J is <=C(1+J), with no arbitrary divisor loss and regardless of actual signed w support. Symmetric absolute row-sum bound (2|xy|<=|x|²+|y|²) gives
 |T_(|j|<=J)|<=C V(1+J) E.
 Multiply betaEnergy: <=C U V²(1+J) log^C N <=C N² log^C N (1+J)/U. Choose J0=floor(U/log^B N), B sufficiently large for fixed requested precision, eventually >=1 as U>=N^a. This pays all |j|<=J0, including exact diagonal and any distinct frequencies in this band, in the NEW bandlimited variance. If J0>=2D²/V the whole variance paid, a below-half-type sufficient region, not a universal above-half claim. With Jmax=2D²/V same argument gives full Gram operator norm <=C(V+D²). No new large-sieve input. At higher f,g, the remaining determinant interval is J0<|j|<fg/(2V). Since UV<=CN, its upper/lower ratio can be as large as D²/N up to logs if UV comparable N (and larger if UV smaller); no conclusion that the interval is empty. Do not equate this additive determinant sector to R312 integer-shift gcd/affine sectors.

## B05 Exact inverse-phase expansion and large cofactor tail payment
For primitive a and u unit f, expand the local Fourier product over ell|f, h=f/ell:
 hat K_f(a inverse(u)) = sum_(ell|f) 1/phi(ell) e(-a N inverse(u mod h) inverse(ell mod h)/h).
 For h=1 phase means 1. This follows by CRT: choosing the constant 1/(p-1) at primes p|ell gives 1/phi(ell), and remaining local phases combine with inverse(ell) in modulus h. All plus signs in this ADDITIVE transform are exact; do not confuse with the signed Mobius coefficients of the original progression expansion. Original w_f still signed. Let Z_(f,a;ell) be corresponding summand of Z, zero for nonprimitive a; preserve u unit f. On all a mod f, primitive restriction only decreases nonnegative energy, and orthogonality modulo h gives
 sum_(a primitive f)|Z_(f,a;ell)|²
 <= C |w_f|²/[f phi(ell)²] U(1+U/h).
 Indeed sum over all f residues is ell copies of h residue Fourier energy; inverse map permutes units h; at most 1+U/h selected u per residue, apply Cauchy within class. Valid h=1 as well. No claim cancellation of Mobius alpha in inverse exponential sum.

Choose L=N^.11 and define Z_tail=sum_(ell|f,ell>L) Z_(f,a;ell). By Cauchy cost tau(f), use selectable divisor subpower tau(f)<=C N^.005 for f<=N^.6, and phi(ell)^-1<=C log² N/ell. For fixed ell<=2D, sum_(D<f<=2D,ell|f)1/f<=C/ell (including ell>D) and 1+U/h=1+U ell/f<=1+U ell/D. Thus
 E_tail=sum_(f,a)|Z_tail|²
 <= C U N^.005 log^C N sum_(ell>L) ell^-3 (1+U ell/D)
 <= C U N^.005 log^C N (L^-2+U/(D L)).
 This is a genuine payment using actual selected coefficient and CRT, not assuming original Full87 factorability. By full Gram norm B04, restored squared cost of corresponding tail polynomial is
 betaEnergy * ||F_tail||²_psi <= C UV N^.005 (V+D²) log^C N (L^-2+U/(D L)).
 With UV<=CN, V<=N, D<=N^.6, U<=N^.335:
 first <=C N^(2.205-.22) log^C N = C N^1.985 log^C N;
 second <=C N^.005 log^C N [N²/(D L)+N D U/L], using UV<=CN again for VU. Since D>=sqrt N/log^C N, these have fixed saving (second summand exponent <=1+.6+.335-.11+.005=1.83). Hence entire ell>L amplitude tail pays arbitrary fixed log accuracy. By triangle in L2, it suffices to bound retained F_small. Its energy E_small<=2E+2E_tail<=C U log^C N, so B04 small determinant payment applies to RETAINED coefficients as well. This legitimately combines B04 and B05 in the same majorant, rather than double counting distinct quadratic decompositions.

## B06 Explicit unresolved inverse-phase determinant sum
Retained Z_small_(f,a)=(w_f/f) sum_(ell|f,ell<=N^.11) 1/phi(ell) sum_(u unit f) alpha0(u) e(-a N inverse(u) inverse(ell)/h), h=f/ell.
 If f has every prime divisor >N^.11, only ell=1 survives, giving exact retained phase sum w_f/f sum_u alpha0(u)e(-a N inverse(u)/f). For actual smooth triples as in R310 numerical model this applies (not a proof actual occupied f all have this property). Small-prime attachments and all ell<=L must remain. No arbitrary replacement by single pure phase for all actual f.
 Sufficient remaining estimate is the REAL signed sum
 sum_(f,a;g,b primitive; J0<|ag-bf-rfg|<fg/(2V)) Z_small_(f,a) conj(Z_small_(g,b)) * (pi²/2) V (1-2V|ag-bf-rfg|/(fg))
 <= C_A N²/[V log^A N] with enough extra logs for betaEnergy and original restoration.
 r is the unique nearest integer as above. Equivalently for fixed f,g,j, solvability requires gcd(f,g)|j; since gcd(a,f)=gcd(b,g)=1, gcd(j,f)=gcd(j,g)=gcd(f,g) for any actual term. This exact arithmetic determinant condition plus inverse phases gives a finite, explicit new target. Cannot replace it by counting possible j, since full row-sum cost (V+D²)U retains D²/N barrier. This is an alternative route to original signed sum, not a necessary condition for F043. It does NOT transfer R312's full shift gcd pruning or R311's bounded prefix complete-period estimates to the infinite weighted v range. No actual beyond-half residual cancellation proved, no independent new theorem about arbitrary smooth moduli. Next exploit inverse phases with literal actual role (one/log vs Mobius) and original signed Full87 support or return to R312 affine switching. Do not repeat already paid tails and small determinants.

## Terminal
F041 no new mathematical estimate; same-family binding OPEN. F043 exact bandlimited positive majorant, additive primitive inverse-phase energy, all small determinants |j|<=U/log^B paid, ell>N^.11 additive-cofactor amplitude tail paid with fixed power margin. Remaining signed inverse-phase determinant correlation OPEN. No new external input, production edits, Lean/kernel or complete formula closure. construction_ready=false.