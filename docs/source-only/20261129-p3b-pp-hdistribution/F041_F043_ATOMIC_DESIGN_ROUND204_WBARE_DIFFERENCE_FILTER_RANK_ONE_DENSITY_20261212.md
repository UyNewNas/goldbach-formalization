# R204 — original Wbare difference-filter separation and rank-one active density

Baseline e3dbab2b588d37a8b39bd2e2468023418d11fd6f (R203); branch compare identical. DESIGN ONLY. Re-read frozen analytic appendix a988cba584d803ae2856a0de50efb582f4f3dd6a, ana:bare-domain, ana:bare-definition, ana:f-phase, ana:phase-variation and original E2 return; re-read B_EXTERNAL_INPUTS.md. Preserve frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs. No new external theorem or axiom, Lean edit or acceptance. This round changes the reduction of the dense remainder rather than adding another quotient-gcd mask.

## A01 Exact product grouping at the original Wbare layer, BEFORE the xi separation

Use the true original fixed d, cross-coprime class C, q interval [q0,q1] with q0~Q, actual product cutoffs B1,B2, original bounded sequences gamma_r,lambda_s,alpha_n and fixed signed h interval (or two sign intervals). Use x=UV, Z=RS, n_i~U,r_i~R,s_i~S, original d=x^o(1), nonzero f=(n1-n2)/(d*q), |f|<=C U/(d Q), true separation |n1-n2|>=U(log x)^(-C_sep). The original H<=x^eps Q Z^2/V and H<=S on the indicated frozen geometry. In ana:bare-definition put z=r1*s1,v=r2*s2,c=n1*v,b=n2*z. Define actual grouped coefficient arrays
 A_z=(Z/z)*1_{z<=B1} sum_{r1*s1=z,r1~R,s1~S} gamma_r1 lambda_s1,
 B_v=(Z/v)*1_{v<=B2} sum_{r2*s2=v,r2~R,s2~S} gamma_r2 lambda_s2.
They are exact, fixed before n1,n2,q,f,h, with divisor envelope x^eps on the original polynomial scales. Any separate original r/s interval restrictions remain in these sums. This is a grouping of the true product cutoffs, not a replacement by new independently chosen coefficients or an assumed periodic model. All arithmetic conditions in ana:bare-domain depend on r_i,s_i only through z or v.

Use the original f-phase cancellation, with gcd(b,c)=1 by the true original cross-coprime conditions. The exact Wbare is
 Z^(-2) sum_{f,q,n1,n2,z,v} alpha_n1 conj(alpha_n2) A_z conj(B_v)/q
   * 1_{n1-n2=d*f*q} 1_{original masks}
   * K_h(mathfrak a*f*inv(b)/c),
where K_h(t)=sum_{original h}e(h*t). No xi Fourier product cutoff is needed on this grouped carrier. In the presence of the actual equality n1-n2=d*f*q and gcd(n1,n2)=1, the original n_i coprimalities with d*q follow: any prime dividing d*q and n_i would divide both n_i. Thus the only q-dependent arithmetic masks left beyond its interval and the equality are (q,mathfrak a)=1 and (q,v)=1; retain (v,mathfrak a*d*z)=1,(z,mathfrak a*v)=1, gcd(n1,n2*z)=1,gcd(n2,n1*v)=1 and the original cross-coprime class (n1*v,n2) in C. All these retained masks are independent of q. This is an exact identity after the q difference filter is imposed, not a claim they describe the original carrier if that filter is omitted. Retain n1!=n2 independently if convenient. For each fixed nonzero f, the original separation is an additional lower endpoint on q, giving a single integer interval I_f within [q0,q1]. The genuine f range may be empty; no artificially small f range is used.

The degenerate reduced modulus m=c/gcd(abs(mathfrak a*f),c)=1 is paid before the new decomposition. For each actual f, c|mathfrak a*f and its ordered factorization n1,v have x^eps choices; n2!=n1 in its original progression modulo d*f costs O(U/(d*abs(f))) choices. The z count is O(Z) with x^eps coefficients and the genuine h sum costs H. Insert 1/(Q Z^2), sum f harmonically: <=x^eps U H/(d Q Z), as R192. Its ratio to U^2/(dQ) is H/(U Z)<=1/U since H<=S,R>=1. Retain the already checked source budget. In all following sums keep the q-independent mask c not dividing mathfrak a*f.

## A02 Exact removal of large divisor terms of the q-v coprimality filter

Use (q,v)=1 iff sum_{e|q,e|v}mu(e)=1. This is an exact linear expansion, so an e-term is not asserted to be an original conductor subset. For a threshold T>=1, split e<=T and e>T; retain all other original masks in both expanded sectors. For each actual fixed f,q,n1,n2,v, the grouped z variable has actual scale Z. Its centered unit inverse t modulo m satisfies z*t=(mathfrak a*f/G)*inv(n2) mod m, G=gcd(abs(mathfrak a*f),c), m>1. The original geometric/divisor argument R192/R197 yields a uniform bound x^eps(H+Z)<=x^eps Z for the absolute sum over the actual z of its coefficient magnitude times the ENTIRE signed h geometric magnitude. Explicitly count nonzero products z*t in one unit residue class at |t|<=T0, obtaining x^eps(1+Z*T0/m), then dyadic shells. This bound is on the enlarged e-term too, since the q-v coprimality was the only mask removed and b,c remain units from the retained masks. No cancellation with different e is assumed.

For fixed e, actual q in I_f divisible by e number O(Q/e) without an additive one; positive actual v divisible by e number O(Z/e). Count n1 by O(U) and determine n2 by the exact relation. Over the genuine nonzero f range of cardinal <=C U/(dQ), insert the original q^-1 Z^-2 and inner Z envelope. The resulting absolute upper bound for each expanded e-term is x^eps U^2/(dQ*e^2). Hence
 |Wbare_{e>T}| <= x^eps U^2/(dQ*T).
Take T=x^delta with delta=sigma+5kappa, or slightly larger with reserve. The original phase loss x^(5kappa+o(1)) ONCE and selectable/normalization allowance x^(sigma/10) leave sufficient reserve for E2-final. This pays the full large-divisor tail of the exact coprimality expansion, not just a mask of the original coprime tuples. It is not multiplied by any previous W2 payment.

## A03 Small-divisor difference filter and the precise dense separated target

For each fixed f,e<=T let
 D_{f,e}(theta)=sum_{q in I_f,e|q,(q,mathfrak a)=1} q^(-1) e(-d*f*q*theta).
Finite orthogonality gives its exact Fourier coefficient 1/q when the true difference is d*f*q, and zero otherwise. Its L1 norm is <=x^eps/Q. To verify, expand the fixed gcd(q,mathfrak a)=1 via divisors b0 of abs(mathfrak a), and use q multiples of lcm(e,b0). If none the term is empty. On the nonempty interval, ordinary partial summation of q^-1 and the geometric majorant min(Q/lcm(e,b0),1/||d*f*lcm(e,b0)*theta||) give L1<=C log(2Q)/Q. Multiplication of theta by the nonzero integer d*f*lcm(e,b0) preserves circle measure; sum over the x^eps actual divisors of abs(mathfrak a). This proof retains the exact q interval and the actual coprimality, not a new assumption of uniform q weights.

Define the genuine q-free carrier
 C_{f,e}(theta)=sum_{n1,n2,z,v}
  alpha_n1 conj(alpha_n2) A_z conj(B_v) e(theta*(n1-n2))
  * 1_{e|v} 1_{all retained q-independent masks of A01}
  * K_h(mathfrak a*f*inv(n2*z)/(n1*v)).
All original n/r/s intervals, z/v product cutoffs, cross class, actual unit conditions independent of q, and the m>1 mask are present. In particular C is NOT an arbitrary independent b,c rectangle: the class and the actual n1,n2 masks remain, and coefficients are actual grouped product coefficients. The exact small-e contribution is
 Wbare_{e<=T}=Z^(-2) sum_{0<|f|<=C U/(dQ)} sum_{e<=T} mu(e)
     int_0^1 D_{f,e}(theta) C_{f,e}(theta) dtheta.
This removes q from the inner arithmetic phase and exposes the joint product coefficient average directly, without the extra xi product-cutoff representation. It also retains the genuine f dependence, not a free target average.

A sufficient stronger, pointwise-in-theta dense estimate would be
 |C_{f,e}(theta)| <= x^eps U Q Z^2 * x^(-delta)/T
uniformly in actual f,e<=T, theta and the original coefficients/class/endpoints. Indeed use L1<=x^eps/Q, sum e<=T and at most C U/(dQ) f, and divide by Z^2, giving x^eps U^2/(dQ)*x^(-delta). For T=x^delta the displayed target is U Q Z^2*x^(-2delta). One may instead attack the exact weighted integral, which is weaker and may exploit cancellations between f,e,theta. This is a sufficient target, not an equivalence of the original supremum and the new supremum, nor a proved signed estimate. For comparison the dense carrier before h summation has O(U^2 Z^2) tuples; the needed ratio to that reference size is (Q/U)*x^(-delta)/T, not a claim that its actual signed size equals that reference. An ordinary absolute geometric/divisor bound after dropping q gives at best x^eps U^2 Z^2 for this C, with no saving. A complete Weil estimate cannot directly be applied to the actual grouped b=n2*z coefficients as though they were periodic or unweighted; actual masks and weights would need separate treatment. The eight original spectral contracts remain unchanged, no new theorem or external premise is added. This reduction is an alternative dense-proof design, not closure of W4/G3/A10/A14/A19/A21 or the original same-spectrum bindings.

## B01 Exact rank-one density in the actual smooth square

Retain R199-R203 actual centered Full87 fixed-rank squarefree shell d,d'~Q, N=2^D0>4, r0=27409..32768,k0=32768, c N^.49<=Q<=N^.5978, literal w(d)=d*lambda_d bounded and nonnegative (the actual reciprocal elementary-symmetric coefficient). Actual cluster primes N^t1<p<N^u1 with fixed t1>0 and bounded fixed-order reciprocal symmetric sums. Verified R176 rough grouped prefix: actual d-independent short a_x on positive odd x>1,x<=C A,A<=C N^.22, C A<Q; long b_y on O(B) integers, A,B>=1,AB<=C N,E_a<=C A,E_b<=C B. Original primitive-to-centered conversion paid once. Use W_B(y)=psi(y/B), fixed nonnegative smooth compact support >=1 on the original long interval. Retain the same positive smooth Cauchy square of R199. First remove the noncoprime conductor and cross-nonunit physical sectors, as proved in R199. For this density calculation keep ALL short pairs x,x' unit modulo M=d*d', including x=x'; do NOT first remove x-dependent masks (close-short-index or short-difference masks) and then claim the rank-one identity. Those masks may instead be handled after this decomposition with compatible bounds, or omitted. Choose U(theta)=1 in R202 (or a common smooth real multiplier independent of x,x', with U(0)>=0; the formula below uses U=1). Thus F(0)=sum_y W_B(y)>=0 is independent of x,x',d,d'.

For each coprime actual d,d' set
 L_B(M)=sum_{k|M, M/k>=B} mu(k).
The R202/R203 exact expansion has the direct nonzero-n terms C_e for e<B, the localized K_e(r) terms for e>=B, and the density subtraction -F(0) L_B(M) on that latter range. The density component in the genuine smooth Cauchy square, after multiplying by E_b, is EXACTLY
 D_B = -E_b F(0) sum_{d,d' coprime} [w(d)w(d')/(dd')] L_B(dd')
             * |sum_{x:(x,dd')=1} a_x|^2.
Indeed the density is independent of x,x' apart from their common unit condition, which is a Cartesian product for each fixed conductor pair. The short coefficients may be complex or signed; no positivity of a_x is required. The full all-divisor subtraction cancels before a scale partition, but the displayed truncated coefficient need not vanish. No arbitrary j-dependent or x-dependent mask is transferred into this exact rank-one formula.

## B02 Uniform scalar approximation to the density, with a strict arithmetic error bound

Write A0=sum_x a_x and A_M=sum_{x:(x,M)=1} a_x. Let
 Lambda_B=sum_{d,d' coprime} w(d)w(d')/(dd') * L_B(dd').
It depends on actual shell and B, not on the short coefficient array. Since M has exactly 2r0 prime factors, |L_B(M)|<=2^(2r0) is a fixed constant. Also |A_M|+|A0|<=C sqrt(A E_a). To remove the unit restrictions only in this density term, observe
 |A_M-A0|<=sum_{x:(x,M)>1}|a_x|.
For each fixed x of the actual polynomial size, there are at most a fixed number of cluster primes dividing x. The reciprocal mass of actual d~Q with a specified p|d is <=C_r/p by the actual fixed-order reciprocal extension sum. Thus for any such x the total w(d)w(d')/(dd') mass of pairs with (x,dd')>1 is <=C_r N^-t1 by positive union over the two conductor sides and these actual primes; restricting to coprime pairs only reduces this envelope. Multiplying the above pointwise difference by |A_M|+|A0| and summing gives
 D_B = -E_b F(0) Lambda_B |A0|^2
       + O_r(E_a E_b A B N^-t1).
Here F(0)=O(B) by the fixed smooth support. The error is <=C_r N^(2-t1), with strict reserve and NO selectable divisor power needed. The scalar Lambda_B is real and |Lambda_B|<=C_r by the bounded reciprocal mass and fixed rank. This is a genuine rank-one reduction of the remaining density piece of the exact smooth square. It implies that for a true short array with zero sum, the whole density term is paid; more generally if |A0|^2<=A E_a*N^-delta0 the density is power-small. No such small-mean premise is asserted for the actual prime-product coefficient. In particular the true positive arrays may have large mean. Decomposing a into a mean and a centered array does not by itself pay the corresponding LOCAL K_e component or its cross terms. This rank-one approximation must not be treated as a full discrepancy bound.

## B03 One-sided density sign on literal rank-gap scales

Suppose the actual B lies in a strict rank gap of the actual cluster, namely
 N^(s*u1)<B<=N^((s+1)*t1),
for a fixed integer s with 0<=s<2r0. Then for every actual squarefree M=d*d' on the coprime shell, e|M satisfies e>=B iff the number of its prime factors is >=s+1: products of <=s primes are strictly below B, products of >=s+1 primes are strictly above the lower endpoint. Consequently
 L_B(M)=sum_{j=0}^{2r0-s-1} (-1)^j binom(2r0,j)
       =(-1)^(2r0-s-1) binom(2r0-1,2r0-s-1).
The alternating binomial partial sum identity follows directly from Pascal and telescoping; no assumption of uniform conductor occupancy is used. Since 2r0 is even, for odd s the coefficient L_B(M)>0. The exact D_B in B01 is then nonpositive because F(0)>=0, E_b>=0, w(d)w(d')>=0 and the short quadratic factor is a modulus squared. Thus on these actual rank-gap scales the entire density correction may be discarded in an UPPER bound for this same smooth Cauchy square. This is a one-sided payment, not an absolute all-log bound. It applies even to complex/signed short coefficients. For even s it has the opposite sign, so dropping it would be invalid; if B straddles rank scales no uniform sign follows. There is no assertion every actual B falls in an odd-s gap; the actual gap can be empty if the displayed endpoints cross. We do not move B or change the original long support to force parity. On other B use the exact scalar formula B02 or keep the density inside C_e as in R203. Even on odd-s gaps the remaining K_e terms have alternating mu signs, and no all-log bound on their dense signed sum is proved. The e<B transition is still treated by its original C_e term, not by dropping the individual subtraction. This is compatible with the exact R202 active-scale partition and whole-conductor masks, subject to keeping the full unit short Cartesian product as in B01.

## B04 Exact remaining design obligation

On the same verified smooth square, the unresolved arithmetic content is the signed localized K_e(r) average (and the e<B transition where e is comparable to B), together with the scalar density contribution on the scales where it cannot be dropped. On odd-s rank gaps the density is nonpositive, but the other terms may still be as large as E_a E_b AB~N^2 by the available absolute estimate. On general scales the new decomposition reduces the density to a single real scalar times the genuine short total sum squared, with a power-small error. It does not establish local-kernel cancellation against that scalar, nor a small mean of the actual short coefficients. Final Abel transfer requires the full remaining square estimate; mixed/smooth-radical and nonclustered consumers remain separate. Complete paid ranks unchanged.

## Status

A01-A03 give exact original Wbare product grouping, a paid large coprimality-divisor tail, and a finite Fourier difference-filter reduction to a specific q-free dense grouped coefficient average. The sufficient signed estimate on that carrier is NOT proved. B01-B03 give an exact rank-one density expression and scalar approximation with a strict arithmetic error, plus a valid one-sided negative-density treatment on literal odd-rank-gap boxes. The remaining signed local kernel is NOT proved. Neither full F041 W4/G3/A10/A14/A19/A21 nor F043 high-rank/nonclustered/P01/P13/P57/P62 closed. Complete paid Full87 ranks remain 27408/32768. No new external theorem or axiom, Lean edits, compilation, independent kernel replay or formula acceptance. construction_ready=false.
