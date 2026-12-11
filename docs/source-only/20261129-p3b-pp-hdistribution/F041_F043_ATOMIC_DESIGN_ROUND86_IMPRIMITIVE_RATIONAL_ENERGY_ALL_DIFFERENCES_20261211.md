# Round 86 — imprimitive rational energy and all-difference payment up to conductor x^.40

Baseline 0da92bcb649cc3956531750ae1a96d12fd6a2b2a, R85 blob a14a1db2603f25523863799c9f7af44a89af7457 re-read. DESIGN ONLY. Frozen 1106, literal rho, original S1/S2, hTail, F041 eight canonical fields and four NumericGates unchanged. New mathematical estimate extends R84 rational collision energy to each term of the exact imprimitive Gauss expansion R82. It pays all nonzero differences on the R71 endpoint class for conductor D<=x^.40, not merely small differences. No new external theorem or axiom, Lean edits/compile, accepted formula or actual row census. High proper conductors above the new cutoff and full-conductor large-difference joint correlation remain unproved.

## S01 pinned inputs

R85 baseline above, R84 blob b5f3f4e3a717e5973ee6729fa5d4e567d5a39773, R82 blob d3e27378830c55c9637e4c92b0c391704b9f737c, R81/R80 multiplicative representation and R75 sharp q-majorant. Frozen analytic appendix 7cf3bbb16cd8924565eb439e474e0674f04631da ana:W2-definition, ana:W3-definition, ana:bare-Cauchy-factor. Fixed f signed nonzero |f|~F, d original positive small-factor integer, a=df, n1,n2~U, n2=n1-aq, c=n1*r2*s2~C*=URS, r1,r2~R,s2~S, b=r1*n2 positive unit mod c. Retain exact Iq interval for q, independent of r1,s,h, dFQ<=C U. Original s,s'~S units mod Nc, signed h,h' nonzero |h|,|h'|<=H, actual fixed omega and |lambda'_s|<=1. H>=1 on nonempty interval and H<=S eventually by original G1/G2 H/S<=x^(-9sigma+eps). All scales polynomially bounded in x, divisor subpower available. W*=U²R²S³, original R73 Cauchy Wbare²<=x^eps U²/(dQ²R²S³) W3_q. Use original positive outer cuts R75/R77 (so G_N=gcd(Nf,c)<x^(4sigma) on remainder); R80 CRT mean and R81/R82 paid whole conductor classes retained within their stated numerical domain. R85 pair masks depend only on s,s' and fixed outer data, not b; new counting bounds hold for any subset of original h,h',s,s' tuples independent of b. This is essential for exact Fourier expansion; no b-dependent inverse-residue cuts introduced. Full-conductor G_N>1 exact vanishing R83 remains valid on any such subset for nonprincipal primitive characters. No assertion all actual occupied words satisfy R71.

## A01–A03 exact imprimitive coefficient and reduced numerator

A01 Fix nonprincipal character chi modulo c with primitive conductor D|c,D>1, inducing chi0 modulo D. Let P_out=product of primes p|c,p not dividing D. For e|P_out put m_e=c/(eD), g_e=gcd(|Nf|,m_e), m'_e=m_e/g_e, L_e=Nf/g_e signed integer. R82 G01 exact Gauss expansion for T_chi(A)=sum_{u mod c,unit}chi(u)e(Au/c):
 T_chi(A)=sum_{e|P_out, m_e|A} mu(e) chi0(e) m_e G_chi0(A/m_e).
Here A integer representative modulo c; divisibility and argument mod D independent of representative because m_e D divides c. Primitive Gauss G_chi0(t) vanishes at nonunits and equals conj(chi0(t))G_chi0(1) at units, |G_chi0(1)|²=D (R81 elementary proof). All e are coprime D. For original pair phase A=Nf k inv(ss') mod c, k=h s'-h' s, m_e|A iff m'_e|k. The k=0 term vanishes on every nonprincipal chi even with fixed pair mask, because constant in b; equivalently primitive Gauss at zero. On k=m'_e t, A/m_e mod D equals L_e t inv(ss') mod D by integer divisibility, using any integer inverse modulo c. Thus if gcd(L_e,D)>1 this entire e term is zero. This vanishing is per e, not a claim for every proper conductor when Nf nonunit.

A02 Set g_s=gcd(s,s'), s=g_s u,s'=g_s v, gcd(u,v)=1. Since s,s' are units modulo c and m'_e|c, gcd(g_s,m'_e)=1. Both g_s and m'_e divide nonzero k; hence k=g_s m'_e j for a nonzero signed integer j. Define w=g_s u v=ss'/g_s, a unit modulo c. Then t=k/m'_e=g_s j and t inv(ss')=j inv(w) mod D. Exact underlying Diophantine condition is h v-h' u=m'_e j. In dyadic gcd stratum G<=g_s<2G (G positive dyadic integer), and |k|<=K with K>=1, have 0<|j|<=J=K/(m'_e G), W/2<w<=4W for W=S²/G. Nonempty stratum J>=1,W>=1/2. If J<1 no nonzero j and contribution zero, so can omit. Keep all original masks and possible restrictions on k or pairs, independent of b. This is exact division, not approximation; no assumption w,j coprime as integers.

A03 For e with gcd(L_e,D)=1, define B_{e,K}(v0) on units mod D as exact sum of original cross weights over nonzero k with |k|<=K, m'_e|k, gcd(j,D)=1 and j inv(w)=v0 mod D using A02. All s,h coefficients fixed. Primitive Gauss vanishing allows discard gcd(j,D)>1. Then the e contribution to Zhat_{<=K}(chi) is exactly
 [mu(e) chi0(e) m_e G_chi0(1) conj(chi0(L_e))/phi(c)] * sum_{v0 unit mod D} B_{e,K}(v0) conj(chi0(v0)).
Use zero coefficient for gcd(L_e,D)>1. This is valid for any original subset independent of b, in particular R85 far pair set. chi modulo c with conductor D is uniquely lifted from primitive chi0 modulo D. All factors outside B have absolute value m_e sqrt(D)/phi(c). No new source theorem.

## E01–E03 rational collision energy modulo D with shortened numerator

E01 At fixed j,w in gcd stratum, at most tau(w)^2 choices of g_s,u,v as in R84 R02. For fixed such triple, solutions h v-h' u=m'_e j differ by (u t,v t), t integer; count <=1+4HG/S since u>S/(2G). Thus absolute coefficient mass at fixed j,w <=x^eps(1+HG/S), regardless of m'_e. No extra factor m'_e in h multiplicity. All sign and unit restrictions only reduce counting upper bounds.

E02 Two residues j inv(w)=j' inv(w') modulo D imply j w'-j' w=ell D. For ell=0, R84 E01 coprime denominator argument gives <=C J W(1+log(2W)) collisions: fixed w,w', number nonzero j,j' at most C J gcd(w,w')/W, sum gcd<=C W² log(2W). For ell!=0, |ell|<=8 JW/D, count nonzero ell <=16 JW/D; fixed j,w',ell gives nonzero integer j'w=jw'-ell D with at most x^eps factorizations (zero product impossible for j' nonzero,w positive). Thus <=x^eps (JW)^2/D modular aliases. This applies to arbitrary integer D>=2, not just primes, and to all actual subsets. Combining with E01 proves
 ||B_{e,K,G}||² <=x^eps (1+HG/S)^2 (K S²/(m'_e G²)) (1+K S²/(m'_e D G²)).
No assumption no aliases; if 8JW<D they are absent. All factorization integers polynomially bounded in x.

E03 Sum G by Cauchy over O(log x) dyadic strata and use H<=S,G>=1:
 ||B_{e,K}||² <=x^eps (K S²/m'_e) (1+K S²/(m'_e D)).
The bound holds also if no stratum nonempty (zero). This is exactly R84 energy with the numerator shortened by m'_e and modulus replaced by D, justified here by the original Gauss divisibility. It does not follow merely by replacing c by D in R84; A02 is needed. No positivity assumed of actual signed coefficients; only positive collision bounds used to control their norms.

## M01–M04 conductor-class joint second moment

M01 Sum squares of A03 e-coefficient over primitive chi0 modulo D. Remove phase factors (unit absolute value), enlarge resulting nonnegative squared norm to all characters mod D by finite orthogonality. Since |G_chi0(1)|²=D on primitive subset, obtain
 sum_{cond chi=D}|Zhat_e(chi)|² <= [m_e² D phi(D)/phi(c)²] ||B_{e,K}||²
 <=x^eps e^-2 ||B_{e,K}||².
Last step uses phi(D)<=D, m_e D=c/e, c/phi(c)<=tau(c). If gcd(L_e,D)>1, left zero. Use triangle across finitely many e or direct absolute sum per e; no claim distinct e orthogonal. Number of e<=tau(c), absorb subpower with smaller input eps.

M02 Original sharp product sample m_b=#(r1,q) yielding b in (0,4UR], gcd(b,c)=1. Each integer b has m_b<=tau(b), since divisor r1 determines n2 and q uniquely (a!=0). Sum m_b<=C RQ. For characters lifted from modulus D, periodize this weight modulo D; each residue contains <=1+4UR/D integers in support, so max periodized weight <=x^eps (1+UR/D). Orthogonality on G_D gives
 sum_{cond chi=D}|M(chi)|² <=x^eps D RQ(1+UR/D)=x^eps RQ(D+UR).
This bound uses actual product length UR rather than independent R,Q moments and works for proper D including D<UR; no hidden injectivity modulo D.

M03 For any subset of primitive characters of conductor D and any e-term, Cauchy with M01/M02/E03 gives
 sum |M(chi) Zhat_e(chi)|/(RQ S²)
 <=x^eps e^-1 sqrt[K(D+UR)/(m'_e RQ S²)] sqrt[1+K S²/(m'_e D)].
This is an absolute upper bound on the e-specific paired sum. Square the scalar (without x^eps) and insert m'_e=c/(eD g_e). The exact two terms are
 B_e² = K(D+UR)D g_e/(e RQ S² c) + K²(D+UR)D g_e²/(RQ c²).
No e factor in second alias term; this cancellation is why the estimate useful even if e large. Bound g_e<=G_N, e>=1:
 B_e² <= K(D+UR)D G_N/(RQ S² c) + K²(D+UR)D G_N²/(RQ c²).
Since sum e<=tau(c), all original e terms for each conductor satisfy the same x^eps upper bound on normalized absolute contribution after taking sqrt. Sum over D|c also costs only divisor subpower, not length of real interval. No external large sieve input. All scales actual, signs retained until bounding.

M04 For K=4HS<=4S², whole nonzero difference range, above simplifies (absolute constants) to
 B_D² <= (D+UR)D G_N/(RQ c) + S^4 (D+UR)D G_N²/(RQ c²).
This is a useful scalar sufficient all-difference condition; if RHS<=C x^(-4sigma-eta) for fixed eta>0, resulting paired contribution <=x^(-2sigma-eta/2+eps) relative to RQ S². This does not prove that every divisor D meets it. D=c,G_N=1 is included in the formula and reduces to an upper bound compatible with R84; for high full conductor large K bound too large, no full proof. The D|a modes from R81 may remain separately paid; M03 itself does not require D not dividing a.

## P01–P03 strict payment through D<=x^.40 on R71 endpoint class

P01 Use R71 exact numerical class with sigma<=.0000005, Tmod in [153/256,.599], b_S=log_x S in [25/128,.1981565], d_gap=log_x(U/Q)<=.000051; c>=URS and log_x(URS)=Tmod+d_gap>=.59765625. RQ exponent Tmod-b_S>=.39949975. For D<=x^.40,
 (D+UR)/(RQ) = D/(RQ)+U/Q <=2 x^.00050025,
 since .40-.39949975=.00050025 and d_gap<=.000051. Constants for dyadic support absorbed explicitly, G_N<x^(4sigma) from prior paid outer cut. First term of M04 then has exponent <=.00050025+.40+4sigma-.59765625<=-.197154 (using 4sigma<=.000002). Second term exponent <=4*.1981565+.00050025+.40+8sigma-2*.59765625 = -.00218625+8sigma <=-.00218225 (compute .792626+.00050025+.4-1.1953125=-.00218625). Both strict. Therefore sqrt bound gives
 sum_{D<=x^.40, residual chi}|M(chi) Zhat(chi)|/(RQ S²) <=x^(-.001091125+eps)
after summing e,D and constants via selectable eps. This is for any allowed original fixed subset independent of b, in particular far pair complement. Fixed strict margin exceeds 2sigma, since sigma<=5e-7. No c intermediate divisor assumption, no N factorization premise other than G_N already cut. Note D<=x^.40 is generally proper on this scale because c>=x^.59765625.

P02 Sum over original outer f,n1,r2,s2 tuples O(F U R S) with dFQ<=C U. Obtain normalized aggregate <=x^(-.001091125+eps) W*/d. This genuinely expands R82 representative payment ~x^.27 and proves a uniform cutoff on the stated R71 numerical class, not only its representative continuous witness. It is not an actual row census; whether actual divisors populate interval (.27,.40] is not counted. On other endpoint classes use literal M04, without asserting fixed cutoff. Strictly disjoint ordering: prior R80 main and R81/R82 paid complete conductor classes on full Z; R85 pair graphs on remaining classes; apply P01 only to leftover far-pair subset with D<=x^.40. Alternatively enlarge paid whole conductor set first, then use R85 projections on remaining conductors; both exact. R84 small-k bound on remaining full conductor retained without duplicate payment.

P03 For c near x^.598, D close to c, K~HS, and H close to S with tiny sigma loss, M04 second term remains large: exponent roughly 4*.196+(.598-.402)+.598-2*.598=.382 (for B_D²). No claim full high-conductor cancellation. This is a comparison of upper estimates, not lower bound on actual W3. Remaining proper D>x^.40, full D=c with gcd(Nf,c)=1 and |k|>x^.19, and original far pair constraints still require signed joint estimate. Exact additional scalar payments can be used where M03/M04 verified with strict margin, but no actual occupied row list supplied.

## B01 final boundary

14 nodes S01,A01–03,E01–03,M01–04,P01–03 plus B01 =15. New all-difference proper-conductor local payment; still need remaining signed W3 <=(W*/d)x^-2sigma to return original Wbare/E3/E2, arbitrary-word actual geometry beyond R71, F041 eight canonical source-to-Lean proof bindings/P43 receipt, P57/P01/P62 complete consumers. Original NumericGates unchanged; this derived alternate estimate does not inhabit original LegalPartition G3. No actual row census, no Lean edits, no compile or accepted formula. construction_ready=false.
