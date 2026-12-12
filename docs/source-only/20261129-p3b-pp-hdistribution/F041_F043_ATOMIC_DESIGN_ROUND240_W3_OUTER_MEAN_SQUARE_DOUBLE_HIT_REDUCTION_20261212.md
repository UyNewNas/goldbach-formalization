# R240 — congruence-preserving W3 outer character mean square; large double-divisor reduction to double hits

Baseline 2abeda69496a937f19be0e91008f0c134b4bd683 (R239), branch compared identical. DESIGN ONLY. Preserve frozen 1106, literal rho/keep/tag, S1/S2, raw hTail, four NumericGates/eight ClassicalInputs. Re-read R225 commit fb96c5b2a11e517a7f8e808dd168e38828aec040, original frozen W3 definition previously read from analytic-appendix.tex blob 7cf3bbb16cd8924565eb439e474e0674f04631da, and R239 B01-B04. Reuse R226 elementary divisor moments, R230 moving owner, R231 bad complement reduction, R232-239 direct presieve and pair gap. No new external theorem or axiom, production Lean edits, compilation, kernel replay, acceptance or occupied census.

## A01 Original W3, keep n1=n2 mod df and average actual outer short variables

Return to the frozen ana:W3-definition BEFORE the W4 completion that discards the congruence. Not a continuation of the equivalent complete primitive W4 character block of R239. Use original positive W3, n1,n2~U, r1,r2~R, s2~S, nonzero signed f on dyadic |f|~F, original n1=n2 mod df, b=n2*r1, c=n1*r2*s2, (b,c)=1, actual inner s~S unit a0*c, h nonzero signed |h|<=H, bounded original lambda'_s and omega_h. Here a0 is the fixed nonzero original phase integer, d the original small-factor parameter. Fix f,n1,r2,s2, so c fixed and original full inner s/h arrays independent of n2 and r1. Retain all original masks; the estimates below enlarge only positive squared norms. This method is NOT licensed after an arbitrary s-only selection depending on n2 or r1, even though R225's pointwise decomposition works for such a selection.

Put g=gcd(abs(a0*f),c), m0=c/g, A=a0*f/g. R224 already pays large g, R222 c|a0*f. On remaining m0>=2, split h by j=gcd(abs(h),m0), m=m0/j, t=h/j, H_j=H/j. Only j<=H nonempty. For m>1 and exact multiplicative conductor ell|m (including nonprincipal ell>1), use R225 A01:
 I_(j,ell)(b)=sum_(chi mod m, cond chi=ell) alpha_chi*chi(inv(b)),
 alpha_chi=tau_m(conjugate chi)/phi(m)*chi(A)*S_chi*T_chi,
 S_chi=sum_(actual s) lambda'_s conjugate(chi(s)),
 T_chi=sum_(actual signed 0<abs(t)<=H_j,unit m) omega_(jt) chi(t).
All unit masks are the original ones at c or m; phase A unit m. Induced primitive characters modulo ell agree on all actual b,s,t unit m; for the extension in positive completion use the corresponding primitive character on units ell, extended by zero on nonunits ell. Terms for m=1 and principal are paid by R225 A02 on the already stated small-g sector. No need for c or m squarefree. The elementary Gauss bound abs(tau_m(chi))<=sqrt(ell) from R223/R225 applies.

## A02 True product collision energy on the character coefficient, without independent S,T losses

At fixed ell, sum |S_chi*T_chi|^2 over actual characters of this conductor; enlarge only to all characters modulo ell on the two original coefficient arrays with original unit masks retained. Finite Parseval counts actual tuples t1,t2,s1,s2 satisfying t1*s2=t2*s1 mod ell. Each t_i nonzero signed, s_i positive, all bounded by fixed multiples of H_j,S. Choose t1,s2 in O(H_j S) ways; choose integer k in |k|<=O(H_j S/ell) such that t2*s1=t1*s2-k*ell, O(1+H_j S/ell) possibilities. The latter product is nonzero on actual tuples, hence at most x^eps signed factorizations by fixed polynomial divisor bound. Thus collision count <=x^eps S H_j(1+S H_j/ell), including exact equality k=0 with no division of zero. Parseval multiplies by phi(ell)<=ell, so
 sum_(cond chi=ell)|S_chi*T_chi|^2 <=x^eps S H_j(ell+S H_j).
Using Gauss bound and phi(m)^(-1)<=x^eps/m gives
 E_(j,ell)=sum_(cond chi=ell)|alpha_chi|^2
 <= x^eps (ell/m^2) S H_j(ell+S H_j).
This improves the pointwise R225 separate S,T Cauchy envelope in a different norm; it does NOT assert a pointwise bound on I beyond R225. For actual completed unit b modulo ell, sum_b |I_(j,ell)(b)|^2=phi(ell) E_(j,ell) by character orthogonality (only actual primitive subset; no multiplication of unrelated estimates).

## A03 Three legal outer mean-square completions using the original congruence

At fixed f,n1,r2,s2, bound the sum of |I_(j,ell)(n2*r1)|^2 over actual n2,r1. On nonempty original f support dF<=O(U) because |f|<=2U/(d*q0), q0>=1, so #n2 in original congruence class is O(U/(dF)). We keep the original (b,c)=1 restriction in all actual sums; dropping it only in an upper bound is accomplished by using the just-defined ell-unit extension of I. In particular multiplication by each actual n2 or r1 is a unit permutation modulo ell.

1. Fix actual n2 and count r1~R by residue modulo ell. Each class has O(1+R/ell) choices. Therefore sum over both variables <=x^eps (U/(dF))*(R+ell)*E_(j,ell).
2. Fix actual r1. Put g1=gcd(abs(df),ell), the period of n2=n1+df*k modulo ell is ell/g1. Each actual n2 residue is attained at most O(1+U*g1/(dF*ell)) times (signed df has same period). Enlarge only the positive residue square to all units ell. Sum r1 gives <=x^eps R*(ell+U*g1/(dF))*E_(j,ell).
3. Group b=n2*r1~UR. At fixed positive integer b the number of original pairs is at most tau(b)<=x^eps, also with congruence retained. Each b residue mod ell has O(1+UR/ell) possible integers. Thus sum <=x^eps (UR+ell)*E_(j,ell).

Relative to the natural original outer count U R/(dF), take the minimum of these three valid upper bounds, namely
 L_ell=min(1+ell/R, g1+ell*dF/U, dF*(1+ell/(UR))).
Constants depending only on dyadic endpoints absorbed. This is a joint original W3 positive-norm estimate, not the false assumption that n2,r1 products are uniformly distributed. Each of the three estimates permits arbitrary further positive outer restrictions; coefficients S,T must still be those of the full original inner vector, independent of n2,r1 at fixed f,n1,r2,s2.

Combining with A02 and normalizing by S^2 gives
 sum_(actual n2,r1)|I_(j,ell)(n2*r1)|^2
 <=x^eps [UR/(dF)] S^2 * L_ell*(ell/m)^2 * (H_j/S+H_j^2/ell).
Select at each fixed f,n1,r2,s2 the exact j,ell components satisfying
 L_ell*(ell/m)^2*(H_j/S+H_j^2/ell) <= x^(-4sigma).
The selection does not depend on n2,r1 and is compatible with A01. Cauchy over the <=tau(c)^2 actual j,ell choices (or Minkowski) pays the sum of these exact inner components in the original positive outer W3 norm at selectable divisor-subpower loss. Sum actual f,n1,r2,s2 (O(F U R S)) using Wstar=U^2 R^2 S^3, obtaining
 W3_selected <= x^eps Wstar/d * x^(-4sigma).
This is a new actual sufficient mean-square gate, independent of the pointwise R225 low conductor gate. For instance the first completion improves the high conductor budget when ell/R is moderate and H_j/S and H_j^2/ell are both small; second retains the real progression period and gcd; third can be useful when df small. At generic primitive ell=m~URS (g,j small) the product-completion factor may be of order dF*S, so the H_j/S term need not yield any strict saving. The gate is not a claim of universal coverage or a census of occupied blocks. Restore original selected/complement split by triangle in the original positive W3 norm, not by subtracting unrelated W4 signed sectors or multiplying earlier savings. Original E2/E3 return and frozen fixed phase/normalization losses still must be checked for any selected consumers. Generic full high conductor W3 and locked eight-field spectral provider remain OPEN.

## B01 Keep actual full positive q interval and exact double-divisor expansion

Use precisely R239 B01-B02 original direct one-free owner, complement n~X<=O(sqrt N), rough squarefree and unit N after charged R231 deletion, actual target-unit physical q~Q, |rho|<=1, original positive n*v<=C0 N, original moving tuple-dependent owner/free interval. Work now on Q>=constant*N^.52 up to O(N^.6); K comparable to N/Q, actual signed t,t' nonzero |t|,|t'|<=K. n=1/mean paid R232. Expand the FULL containing positive q square after outer Cauchy as R239 B01, retaining actual q unit N,n,n' (the scalar q-unit reduction R234 charged), and then restrict to actual disjoint complement n,n' using R238. No signed enlargement of an arbitrary physical q subset after pair expansion. At fixed actual bvec,bvec',t,t', the original two intervals in q intersect to one integer interval J in the containing shell, with w=N+tq,w'=N+t'q positive <=C0 N. Restrict actual n,r,a,n',r',a'-only selections, and any t,t'-only restrictions independent of q. Do not impose a new coupled q restriction in this CRT step. Other bad physical pair sectors can be charged separately as in R237-R239 using positive individual envelopes; do not assume CRT works after arbitrary deletions.

Internal a|r|n, a'|r'|n', both >1, squarefree and coprime. Centered factors on the actual q-unit carrier are A(q)-1/phi(a), A'(q)-1/phi(a'), where A(q)=1_(a|w), A'(q)=1_(a'|w'). Retain exact signed original coefficient mu(r/a)mu(r'/a')*aa'/(nn') and original tuple weights (conjugate on primed side). Original rough mask B_z(w)B_z(w') retained. No new mask or weight. Define at fixed actual outer tuple and interval J the following exact original rough counts with q unit Nnn':
 C0=sum_(q in J) B_z(w)B_z(w'),
 C1=sum_(q in J) B_z(w)B_z(w') A(q),
 C2=sum_(q in J) B_z(w)B_z(w') A'(q),
 C12=sum_(q in J) B_z(w)B_z(w') A(q) A'(q).
They are counts on the identical interval and unit domain, not independent rough densities. Centered product sum is C12-C1/phi(a')-C2/phi(a)+C0/[phi(a)phi(a')].

## B02 Pay all one-sided centering errors even on large double-divisor products

Temporarily use the original double upper Brun polynomial from R239 B03. Its replacement error for the full centered product and for each of its four separate pieces is at arbitrary fixed squared log precision on any selected internal pair carrier: the proof uses the positive internal envelope of R239 B02,
 sum_(actual tuples,r,a) M(n)/n * a(1_(a|w)+1/phi(a)) <= C log^C N tau(w)^C,
 and its fixed moments on physical w!=N. Multiplying by the gap indicator/support and tau(w)tau(w') is exactly R239 B03. This controls each term separately (including the pure mean product), so after the following calculation one may return to the genuine rough counts C12,C0 with the gap charged at sufficient accuracy. No uncharged replacement of a critical signed term.

At fixed actual upper-projector divisors c1,c2, as R239 B04 the rough congruence conditions are either empty or a single class modulo a product of small primes coprime to nn'. Along with q unit Nnn' the complete density for the event A is exactly 1/phi(a) times the base density: a|n, t,N unit a, and CRT reduction of the units mod n onto units mod a has equal fibres. This is independent of a' (only n' unit mask present), since gcd(n,n')=1. Same for A'. Both counts in actual interval J equal their exact complete density times |J| with error O(tau(Nnn')), by finite Mobius on unit masks and one-residue interval floors, as R239 B04. Hence for the fixed c1,c2,
 C1_upper-C0_upper/phi(a)=O(tau(Nnn')),
 C2_upper-C0_upper/phi(a')=O(tau(Nnn')).
Here the notation refers to the corresponding counts with this fixed pair of Brun divisors, before summing their signed coefficients. Insert in the four-term centered expression:
 C12_upper-C1_upper/phi(a')-C2_upper/phi(a)+C0_upper/[phi(a)phi(a')]
 = C12_upper-C0_upper/[phi(a)phi(a')] + O(tau(Nnn')*(1/phi(a)+1/phi(a'))).
The displayed equality is an error bound on the fixed pair term, not a pointwise independence of rough counts. Unlike R239 B04's double CRT remainder, this error carries inverse single-divisor densities.

Restore coefficient aa'/(nn'), so endpoint error per pair of original complementary tuples, r,a,r',a',t,t',Brun terms is <=N^eps (a+a')/(nn')<=N^eps X/(nn') by elementary totient bound and a<=n~X,a'<=n'~X. Sum actual t,t' at O(K^2), divisor selections and original complement tuples using fixed divisor profile and harmonic sums sum_(n~X) M(n)tau(n)^O(1)/n<=log^C N. Number of actual upper projector pairs is N^o(1) from original R61; absorb only here in the fixed power reserve. After outer Q, the total signed one-sided endpoint error <= C_eps Q K^2 X N^eps <= C_eps N^2 (X/Q) N^eps. Since X<=O(sqrt N) and Q>=const*N^.52, this is <=N^(1.98+eps), arbitrary fixed squared log precision. More generally valid whenever X/Q has a fixed power margin. This holds WITHOUT any upper bound on aa', even aa'~N.

Return both surviving terms to the original rough masks with charged B03 gap (they are separate original internal pieces with the same positive envelope). We have rigorously proved for the exact selected internal pair carrier, after restoring all original signed tuple and divisor weights,
 Q*Pair_centered = Q*Pair_double_hit_minus_true_mean + O_A(N^2/log^(2A) N),
 where Pair_double_hit_minus_true_mean sums C12-C0/[phi(a)phi(a')] with the exact original aa'/(nn')*mu(r/a)mu(r'/a') coefficient. This is a signed equality up to absolute error on the full containing positive square; no assertion about the sign of the remaining correlation. It applies to high internal products and completely primitive r=n,a=n,r'=n',a'=n'. It improves R239 by eliminating all one-sided incomplete interval terms even in that region. It does not say the double hit itself has a strict small absolute upper bound.

## B03 Exact remaining two-residue discrepancy, and why ordinary CRT cannot finish it

At fixed disjoint n,n',a,a',t,t', double hit is a single residue class q=q_* mod aa' via CRT, with q_* determined by q=-N inv(t) mod a and q=-N inv(t') mod a'. C12 counts that class on the original actual interval J with q unit Nnn' and B_z(w)B_z(w')=1. C0 is the actual base rough count on the identical J and unit domain. The remaining target on the original weighted pair carrier is
 |sum_(actual tuples,r,a,r',a',t,t') original_weights * mu(r/a)mu(r'/a') aa'/(nn') * [C12-C0/(phi(a)phi(a'))]| <= C_A N^2/(Q log^(2A) N).
This is the actual large-product two-residue discrepancy, not a new assumption of independent short-variable or rough densities. R239 B04 already pays aa'<=Q N^-delta. R240 B02 covers the one-sided center terms for all aa', so only this joint discrepancy remains. If aa'~N and Q<=N^.6, each J has at most O(1) hits of q_* mod aa', yet the sum is over many actual n,n',t,t' and original signed weights. A termwise O(1) bound cannot establish the desired total. Need genuine averaging of these actual CRT residue locations (or an alternative valid analytic bound). No proof of this generic double-hit discrepancy, or full F043/raw hTail, no-free/multi-short or original lower physical shells. No claim of automatic independence from disjoint n,n'.

## Terminal

A01-A03 give a new congruence-preserving W3 outer mean-square gate using product collision energy and the minimum of three actual short-variable completions; full high-conductor primitive sector not closed. B01-B03 eliminate all one-sided centering errors on high physical shells even at aa'~N, leaving a precise weighted double-hit-minus-true-rough-mean discrepancy. F041 locked eight-field same-family construction and F043 dense joint endpoint/exhaustive consumer return remain OPEN. Full87 prior record 27408/32768 not re-censused; construction_ready=false. No added external theorem/axiom, production Lean edit, compilation, kernel replay or acceptance. A/C/G19 untouched.
