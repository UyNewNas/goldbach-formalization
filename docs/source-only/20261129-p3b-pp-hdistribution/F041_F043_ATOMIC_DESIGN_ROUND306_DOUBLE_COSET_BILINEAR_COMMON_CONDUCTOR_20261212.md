# R306 — actual nonzero double cosets and bilinear dispersion with common-conductor payment
Baseline R305 c3fab64310c7da6dad11d1880de8ed5088e23fed. DESIGN ONLY. Frozen 1106 S1/S2, eight ClassicalInputs, actual alpha/beta, Full87 signed W/rho/keep/tag/owner and physical gates unchanged. No new external theorem, production edit, compilation, kernel or full formula credit.

## A01 Explicit nonzero double-coset parametrization at original observing frames
Read actual Part3CuspKloostermanMatrix 7dc5f271c2028bf0ae174f3ffaa272c7276ec2ab, Part3ActualCuspWidthNormalization 46e083f84617f8a7c0c5d6dd8614acdc1daa40ea, Part3OriginalNonzeroCuspOneSource 84c54052412a8b1980203929c96a4acfd5776787, sourceTrace fcd1b015e6ca2bfed6361dead6adca27e8a36ced. The actual original (old) frame sigma1=[[sqrt(z),0],[sqrt(z),1/sqrt(z)]], infinity frame identity. For gamma=[[a,b],[z j,d]] in Gamma0(z), put c=z j+d, A=a+b, k=-j. Then d=c+z k, and
 gamma sigma1=[[sqrt(z) A,b/sqrt(z)],[sqrt(z)c,(c+zk)/sqrt(z)]],
 A d - b c=1.
 Thus for nonzero lower-left choose effective central sign so c>0; gcd(c,z)=1 since d unit modulo z; gcd(d,c)=1 implies gcd(k,c)=1. The two ratios are A/c and d/(z c)=1/z+k/c, with A z k congruent 1 mod c. No assumption c prime. Left unit translations change A by multiples c, right unit translations change k by multiples c (bottom right of gamma sigma1 increases by integer multiples sqrt(z)c), and preserve c. Right translation corresponds to actual normalized cusp stabilizer because sigma1 n(1) sigma1^-1 is integral Gamma0(z); direct multiplication gives entries [[1-z,z],[-z,1+z]]? compute correctly below. In fact sigma1 n(h) sigma1^-1 = [[1-z h,z h],[-z h,1+z h]]. Effective central signs already quotiented.

Conversely given c>=1 coprime z and k mod c unit, choose integer representative k, d=c+zk, A inverse d mod c. Put b=(A d-1)/c, a=A-b, j=-k. Then det gamma=A d-b c=1, gamma in Gamma0(z), and lower-left of gamma sigma1 exactly sqrt(z)c. For c=1 use its unique residue, A=0 or any integer, d=1+zk, b=A d-1; same determinant proof. Distinct representatives with same c,k mod c are equivalent: first right-translate to make their k equal, then A differs by multiple c because d unit mod c; left-translate to make A equal, upper-right then uniquely forced by determinant. Thus for c>0 the actual effective parabolic double coset is in bijection with units mod c. This explicitly realizes the same finite PhysicalUnit c used by existing cuspOneMatrixSum; no extra z or central multiplicity. The old phase for arguments (r,s) in original matrix order is
 e(r A/c+s d/(z c))=e(s/z)e((r inverse(z) inverse(k)+s k)/c).
 Summing k, inversion permutation gives existing cuspOneMatrixSum_eq_phase_mul_kloosterman:
 S_inf,1(r,s;sqrt(z)c)=e(s/z) S(r inverse(z),s;c).
 In original sourceTrace geometry z l Y0 m n the call is modulusTerm spectralTest z n m c: r=n positive infinity argument, s=m signed cusp-one argument. Therefore the matrix-order phase is e(m/z), not e(n/z) when using sourceTrace argument names. The actual dephase and original spectral conjugation orientation must remain matched; cannot swap marks or use absolute value in phase. This is a mathematical identification of the literal NONZERO double cosets and complete sum, reusing already present finite phase theorem. The zero lower-left case at z=1 is not covered by this bijection; do not deduce no diagonal from it. Original transformed test trace has no additional independent diagonal per registered S01 audit, not re-proved here. One attempted overlay lookup Part3OriginalOppositeMarkedKuznetsov returned 404; did not freshly check modulusTerm definition's scalar/test, only its call and earlier registered normalization. Actual classical pointwise Kuznetsov binding and same-family sourceTrace remain OPEN. No new formal acceptance; do not duplicate existing nonzero phase proof.

## B01 Return to original bilinear signed target, not R303 generic stronger variance
Read actual_conductor_prefix_data 99d02c652998614dc047e3a5cd9ba76e98c5f8c8, actual highCellErrorAbove 055a246bd5f3b452dfbcb8810963b62ea555eae3, actual selected role and SW 7ed544ce449607fed83609d72fb4d4084c4a11c2. R298 direct high-conductor aggregation gives S=sum_f W_eff(f) sum_(u,v) alpha(u) beta(v) K_f(uv), with original v coefficient unfiltered, after already paid inducing mask deletion. Use ORIGINAL full alpha,beta, zero-extended to actual integer prefixes U,V; no n=N removal needed for this identity, its contribution may be paid separately if desired after this step. Same original atom data: |alpha|<=1, sum |beta|^2<= V log^C N, UV<=C N, U,V>=N^a for fixed a>0, U<=N^.335 eventually by actual selected medium upper x^(1/3+zeta/2), zeta<=.001, x<=TN and fixed prefix factor. Q<=N^.6, D<f<=2D in original f>H* log-sqrt range and squarefree coprime N; eventually D>U. Write w_f=W_eff(f), |w_f|<=log^C N, no alteration of signs/cells. Fix dyadic band. By Cauchy ONLY on beta,
 |S_D|^2 <= (sum_v |beta(v)|^2) T_D,
 T_D=sum_(1<=v<=V) |sum_(f in band) w_f sum_(u<=U) alpha(u) K_f(uv)|^2.
 Unlike R303 this uses actual separable alpha/beta; no assumption of generic product sequence. Sufficient T_D<= N^2/(V log^B N), equivalently order U^2 V up to actual UV comparable (use exact N bound in all estimates). B chosen to absorb beta's fixed divisor moments and owner/mode/dyadic logs. No new premise that it holds. Expand T_D by (f,g,u,u'); kernel
 C_{f,g}(u,u')=sum_(1<=v<=V) K_f(u v) K_g(u' v).
 Actual f-unit masks retained: if (u,f)>1 or (u',g)>1 corresponding kernel is identically zero. Restrict to units only inside the exact expansion.

## B02 Complete period cancellation between unequal conductors, uniform short remainder
Set l=lcm(f,g). For f!=g, at least one prime p divides exactly one of f,g (squarefree). Local mean over v mod p is sum k_p(u v)=0 (u unit), so complete correlation sum over v mod l vanishes exactly by CRT. If f=g the complete sum is product of local correlations. For BOTH cases bound full-period absolute mass by 2^omega(l): each prime occurring in only one modulus has sum_x |k_p(u x)|<=2, prime common to both has sum |k_p(u x)k_p(u' x)|<=2 since |k_p|<=1. Therefore summation over any incomplete consecutive period segment has absolute value <=2^omega(l). For f!=g decompose [1,V] into full periods and one remainder, yielding |C_{f,g}|<=2^omega(l). This does not require l<=V, and when l>V it is just a valid crude bound by full absolute mass, not a claim incomplete cancellation. For f=g,
 C_{f,f}=(V/f) R_f(u,u')+O(2^omega(f)+|R_f(u,u')|),
 R_f=sum_(v mod f) K_f(uv) K_f(u'v).
 Absorb |R_f|<=2^omega(f). For any fixed epsilon>0, 2^omega(l)<=tau(l)<=C_e N^epsilon since l<=4D^2<=4N^1.2, using existing selectable divisor subpower. No use of beta SW or changed alpha.

## B03 Pay same-conductor correlations, including distinct selected variables
For unit u,u' mod f, local k_p(uv) on v unit is indicator v=N/u mod p minus 1/(p-1), zero at v=0. The complete local correlation is
 R_p(u,u')=1_(u=u' mod p)-1/(p-1).
 Therefore |R_p|<=1 if p|u-u', else 1/(p-1), so |R_f|<=sum_(h|f,h|u-u') 1/phi(f/h). For u=u', sharper |R_f|<=1. For u!=u', h<=U (as nonzero difference), number of ordered pairs with h|u-u' <=2 U^2/h. Thus
 sum_(u,u'<=U units) |R_f(u,u')| <= U + 2 U^2 sum_(h|f,h<=U) 1/[h phi(f/h)]
 <= U + C (U^2/f) tau(f) log^2 N.
 Here (f/h)/phi(f/h)<=log^2 N as R304; no pointwise N^eps on critical logarithmic errors, selectable subpower harmless on this power-saving sector. Since U<=N^.335, D>=N^.5/log^C N, U/D has fixed saving; choose epsilon=.005 so expression <=C U. Sum same-f complete period contribution with |w_f|^2, |alpha|<=1:
 |T_same,main| <= C V U log^C N sum_(D<f<=2D)1/f <= C UV log^C N.
 Same-f incomplete remainder <=C D U^2 N^.005 log^C N. After multiplying by beta energy V log^C N,
 cost <= C [UV^2 + V D U^2 N^.005] log^C N
 <= C [N^2/U + N U D N^.005] log^C N
 <= C [N^(2-a)+N^1.940] log^C N.
 Fixed positive power savings pay arbitrary log budget. This is diagonal in the conductor f,g but includes genuine u!=u' terms. No inference that the entire T_D is nonnegative termwise. R303 earlier n-diagonal is different decomposition, not double counted.

## B04 Pay distinct conductors with sufficiently large common factor
Let G_D=max(1,ceil(N^.02 D^2/V)). Consider f!=g in band with gcd(f,g)>=G_D. Number of such ordered pairs <=sum_(d>=G_D,d<=2D) floor(2D/d)^2 <=C D^2/G_D (if G_D>2D no pairs). By B02 complete period cancellation and the uniform remainder, summing absolute values over these f,g and u,u' yields
 |T_largegcd| <= C U^2 D^2 N^.005 log^C N/G_D.
 Multiply beta norm to obtain
 V log^C N * |T_largegcd| <= C (UV)^2 [D^2/(V G_D)] N^.005 log^C N
 <= C N^(2-.015) log^C N.
 This is a NEW paid sector at any requested owner log accuracy, independent of existence of long free slots, uses actual bilinear factorization. In the extreme G_D=1 it pays all unequal pairs (if size relation allows); no claim this occurs in actual above range. Threshold chosen with fixed .02 margin; can choose smaller arbitrary fixed margin with correspondingly smaller divisor loss. No assumption l is prime, no artificial restriction gcd(f,g)=1 in target. Actual signed w_f w_g conjugate retained in expansion; absolute majorants only for these paid sectors. To infer bound on S_D, use |S_D|^2<=betaEnergy * (paid terms + real residual); do not take square root of a potentially negative separated term.

## B05 Exact remaining bilinear non-diagonal (small gcd, long combined modulus)
 Residual T_far=sum_(f,g in band,f!=g,gcd(f,g)<G_D) w_f conj(w_g) sum_(u,u') alpha(u) conj(alpha(u')) C_{f,g}(u,u').
 Need upper bound T_far <= C N^2/(V log^B N), sufficient for original signed target with proper beta-energy budget (or direct S_D bound remains allowed). In this residual lcm(f,g)>D^2/G_D, roughly V/N^.02 when G_D>1; not necessarily >V itself, so do not label all residual as longer than V. Complete-period mean is zero but incomplete residue sums of the true kernel pair weighted by actual alpha and w remain; entrywise O(N^eps) costs V U^2 D^2 after beta energy, ratio D^2/V to N^2, not enough. This explicit residual uses actual selected-role coefficient and original W_eff; original beta was used only through its L2 norm, so this Cauchy may be too strong and cannot be asserted necessary. Next investigate alpha's specific rough role and uniform auxiliary SW within the two-conductor incomplete correlation, or keep beta and use actual factorability of Full87. No further generic R303 variance bound. No new hypothesis or change to original numerical gates, no occupancy census.

## Terminal
F041 explicit actual nonzero parabolic double-coset bijection and phase orientation, remaining pointwise complete sourceTrace/classical spectral family binding OPEN. F043 actual bilinear Cauchy reduction, full same-conductor and large-gcd unequal conductor sector payment with fixed power margins; small-gcd incomplete correlation OPEN. No new external input, production edit, Lean/kernel or complete formula credit. construction_ready=false.