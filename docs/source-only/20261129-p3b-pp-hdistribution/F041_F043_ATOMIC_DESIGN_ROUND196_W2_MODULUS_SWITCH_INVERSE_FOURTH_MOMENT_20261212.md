# R196 — direct W2 sparse inner support via modulus switching and full inverse fourth moment

Baseline 0d0558a78cfcadff9dfeb36dea3b0a8048414e06 (R195); branch compare identical. DESIGN ONLY. Frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs unchanged. No new external theorem or axiom, Lean edit or acceptance.

## A01 Original W2 modulus-switch counting for sparse actual inner supports

Retain R192-R195 original W2 at fixed d, xi, cross-coprime class and endpoints, actual q_f=(n1-n2)/(d*f) integral in [q0,q1], q0~Q, f and n1-n2 nonzero, actual b=n2*r1,c=n1*r2*s2, n_i~U,r_i~R,s_i~S, all original units. The original outside coefficient is <=C_const/(Q R^2 S^2). Keep the true bounded inner coefficient lambda'_s and the whole original fixed signed h interval (or the union of its two sign intervals). The actual H<=S after selectable losses. Write C=URS, D_b=UR, G=gcd(abs(mathfrak a*f),c), m=c/G>1, a0=mathfrak a*f/G. On a nonempty signed dyadic f block |f|~F one has F>=c_const. The m=1 sector was separately paid in R192.

Select any inner s support with at most L possible s for each fixed (n2,r1,f,d,xi), independent of n1,r2,s2 and hence independent of the varying c. The support may be further restricted by all original masks and by arbitrary outer-tuple masks or h-independent inner masks. This is a selection of the actual W2 expression, NOT a claim that the original full inner coefficient has such sparsity. For every fixed actual (n2,r1,f,s), enumerate G|abs(mathfrak a*f) as a positive enlargement. The actual centered representative t of a0*inv(b*s) mod m is a nonzero unit with |t|<=C_const C/G. Its exact congruence gives
 c | G*b*s*t-mathfrak a*f.
First exclude the equality G*b*s*t=mathfrak a*f. For each nonzero polynomial-size integer on the right there are <=x^eps possibilities for actual c, and <=x^eps original ordered triples (n1,r2,s2) factoring c. This preserves the original q_f relation in the exact expression; ignoring it in this positive count is legitimate but incurs the explicit cost below. The true h sum has absolute geometric bound C_const min(H,C/(G*|t|)). Sum this over nonzero signed |t|<=C_const C/G, using min<=C/(G*|t|), and then over actual divisors G|abs(mathfrak a*f). The result is <=x^eps C for the whole actual c,triple sum at fixed (n2,r1,f,s), with nonzero switched integer. All phases are summed over the original h interval first, and all polynomial-size divisor losses are selectable. Thus the total absolute inner-and-outer contribution before the W2 coefficient is <=x^eps F D_b L C. Inserting the actual W2 outside coefficient gives
 |W2_nonzero_switched_integer| <= x^eps (U^2/(d Q)) * (d F L/S).
The distinction from R192's retained-congruence full inner bound is that this argument gives genuine proportionality to L, at cost dF. The minimum of the two upper bounds is allowed; their savings must not be multiplied.

## A02 Exact zero of switched integer and actual sufficient gate

The excluded equality is an exact integer equality b*s*t=a0, so for fixed f,G its nonzero right side permits at most x^eps actual tuples (n2,r1,s,t) by fixed divisor counting, since b=n2*r1 and t is a signed nonzero integer. Sum the actual G divisors at cost x^eps. For each fixed such tuple, n1 differs from n2 by a nonzero multiple of d*f, so at most C U/(d*|f|) possible n1, without an additive diagonal term. Count r2,s2 by O(R S); actual q_f range, class, and G/m identities only decrease this count. The true h sum is bounded by C H. Summing f harmonically (or over one dyadic block) and inserting the actual outside coefficient gives
 |W2_zero_switched_integer| <= x^eps U H/(d Q R S).
As in R192, H<=S, U>x^sigma and R>=1, so this sector has saving at least sigma before selectable losses and the single phase cost x^(5kappa+o(1)), enough after the original x^(sigma/10) allowance for E2-final's sigma/2. It is distinct from m=1, which is excluded throughout this calculation.

Consequently on the actual selected sparse support a sufficient gate is
 L <= S*x^(-delta)/(d F), delta=sigma+5kappa,
with fixed constants/selectable eps as usual. For all f blocks, use F<=C U/(dQ) or the literal smaller F for each nonempty block. For example if dF<=x^.001 and L<=S*x^(-.002), the nonzero switched sector has strict .001 saving, more than the original delta on the R104 parameter regime sigma<=1/2000000,kappa<=sigma/100; no claim all source blocks meet that illustration. The zero sector has its separate original budget. This is an actual original W2 result covering all original h frequencies of such sparse inner supports, including supports depending on n2,r1,f. It is not an asserted improvement of the enlarged W4 norm, not an assumption of sparsity of the actual frozen coefficient, and not an extra factor to multiply by R193-R195's overlapping selections. The dense inner support L~S and small-G/small-inner-gcd complement do not satisfy this sufficient gate in general. No complete W2 saving or W4/G3/A10/A14/A19/A21/same-spectrum closure.

## B01 Full conductor-harmonic fourth moment of the true inverse short polynomial

Retain R189-R195 centered additive surrogate on the actual Full87 shell d~Q, N=2^D0>4, k0=32768, fixed r=27409..32768, actual squarefree cluster conductors with literal bounded w(d)=d*lambda_d. The original primitive-to-centered conversion is paid once on actual nonzero shifted products, as R189/R190. Use a verified R176 rough grouped Abel prefix: actual d-independent short a_x supported on positive odd products with x<=C A containing an odd prime, long b_y on an interval of O(B) points, E_a=sum|a_x|^2<=C A,E_b=sum|b_y|^2<=C B, AB<=C N, c N^.49<=Q<=N^.5978. Write
 S_d(h)=sum_{x:(x,d)=1} a_x e(-h*N*inv(x)/d).
The following estimate on the complete harmonic carrier requires no h cutoff, no rational-arc assumption and no deletion of good/bad conductors.

Enlarge the nonnegative sum of |S_d(h)|^4 over primitive h to all h modulo each actual d. Expand its fourth power and sum the complete h period by exact additive orthogonality. Since N is a unit mod every actual d, the congruence is precisely
 inv(x1)+inv(x2)=inv(x3)+inv(x4) mod d,
with all four genuine units. The weight of each surviving tuple is d times its actual coefficient product a_x1*a_x2*conj(a_x3*a_x4). Its rational equality counterpart is
 1/x1+1/x2=1/x3+1/x4.
If rational equality fails, multiply by the nonzero product x1*x2*x3*x4 to get a nonzero polynomial-size integer
 P=(x1+x2)*x3*x4-(x3+x4)*x1*x2.
Every actual surviving d divides P, so the total d weight is <=N^eps Q by elementary divisor counting. Sum the absolute coefficient products over these nonzero tuples using (sum|a_x|)^4<=C A^2 E_a^2. Their contribution to the genuine expanded nonnegative fourth moment is bounded in absolute value by N^eps Q A^2 E_a^2. No independence of the actual h,d arithmetic is assumed.

For exact rational equality, fix the positive rational value a/b in lowest terms of 1/x1+1/x2. It has polynomially bounded numerator and positive denominator, and a>0. Every positive pair (u,v) representing this value satisfies
 (a*u-b)*(a*v-b)=b^2.
Neither factor is zero since a/b=1/u+1/v>1/u and >1/v. Conversely a factorization determines u,v uniquely if the integers satisfy the original relation. Hence the multiplicity of representations of any given value is <=N^eps by divisor counting. Let C_a/b=sum_{(u,v):1/u+1/v=a/b} |a_u a_v|. Finite Cauchy on each fiber and summing over rational values gives
 sum_{a/b} C_a/b^2 <= N^eps sum_{u,v}|a_u a_v|^2 = N^eps E_a^2.
On the exact rational-equality tuples the sum of actual conductor weights d is at most C Q^2 (O(Q) actual d of size O(Q)); unit conditions can only reduce the absolute sum. Thus their contribution is <=N^eps Q^2 E_a^2.

Combining proves the uniform full primitive inverse fourth moment
 sum_{actual d~Q} sum_{h mod d, (h,d)=1} |S_d(h)|^4
 <= N^eps (Q^2+Q A^2) E_a^2.
All bounds apply to the SAME exact complete-period expansion. On the actual illustrative A<=C N^.22 and Q>=c N^.49, A^2<=C Q with strict power reserve. Thus the whole fourth moment is of diagonal order N^eps Q^2 E_a^2. This uses only the actual short inverse polynomial, exact fixed-target orthogonality, and rational divisor counting. It is not the registered multiplicative character moment of R174; here the moment is for additive inverse frequencies. It does not claim a uniform pointwise bound or signed cancellation in the entire discrepancy.

## B02 Real joint amplitude profile payment beyond the long-amplitude extremes

Retain the true long polynomial B_long(t)=sum_y b_y e(t*y) and the exact original selected centered discrepancy on arbitrary subsets of actual primitive (d,h), with literal w(d)/d. The actual reduced-fraction spacing bound R190-R195 gives sum|B_long(h/d)|^2<=C(B+Q^2 log(2Q))E_b on the same full shell. Select the true joint profile
 |S_d(h)|>=M_s>0, |B_long(h/d)|<=M_b.
This selection need not be rational or contiguous. On it |S|<=|S|^4/M_s^3. By triangle on the original signed sum and B01, when A^2<=C Q,
 |E_profile| <= N^eps Q E_a^2 M_b/M_s^3.
There is also the alternative bound via Cauchy on the SAME selected set and |S|^2<=|S|^4/M_s^2:
 |E_{|S|>=M_s}| <= N^eps E_a*sqrt(E_b)*sqrt(B+Q^2)/M_s.
Take the minimum when both apply. These are actual selections on both polynomials, not assumptions on their amplitudes. On the nominal A<=C N^.22, Q<=N^.5978, |B_long|<=N^.39, E_a<=C A, choose M_s=N^.143. The first estimate has exponent
 .5978+2*.22+.39-3*.143=.9988,
with strict .0012 reserve. This pays every such genuine joint profile including any actual high short amplitudes with long coefficient of square-root scale in the nominal B~N^.78 case. Unlike the R194 large-long-amplitude payment, this is a payment in the long intermediate-amplitude band, although not at the short square-root scale. If M_s>N^eps max |S_d| on a particular box the selection is empty. No actual amplitude occupancy is asserted.

More generally for short threshold exponent s, upper long threshold exponent b, and A<=N^alpha,Q<=N^zeta, the sufficient condition is zeta+2alpha+b-3s<1 with fixed strict reserve. At typical simultaneous square-root scales s=.11,b=.39 on the nominal box this upper exponent is 1.0978, still insufficient. If selecting extremely high short amplitudes without a bound M_b, the second displayed estimate may be used with actual energies. For an arbitrary harmonic subset of cardinality L, B01 also gives sum_selected|S|^2<=N^eps Q E_a sqrt(L) by Cauchy, so the return is
 |E_selected|<=N^eps sqrt(E_a E_b) L^(1/4) sqrt((B+Q^2)/Q).
At Q=.5978 and E_a E_b<=C N, B<=C N this pays L<=N^.80 with strict reserve (highest-shell exponent .5+.20+.2989=.9989; the B term <=.955 if Q>=cN^.49 and L exponent .80). These selections are alternative or disjoint parts of the exact original harmonic carrier, not gains to multiply by R193-R195. No h-dependent short coefficient inside S_d is allowed in the fourth-moment argument. The estimates are uniform on the verified original Abel prefixes and transfer only on those groups via R176. Other mixed/smooth-radical and nonclustered consumers remain separate.

## B03 Quantitative limit of using simultaneous rational arcs as a dense cover

R195's selected union is ||k*h/d||<=H/d for some 1<=k<=K. Dirichlet pigeonhole on the K+1 points 0,t,...,K*t (t=h/d) ensures such an approximation with ||k*t||<=1/K. Hence H>=d/K is a sufficient cover of the whole circle on that conductor, at KH comparable to at least d. Conversely for H<d/2, the circle measure of the set for a fixed k is exactly 2H/d (multiplication by k preserves circle measure), so the union has measure at most 2KH/d. More directly on actual integer h modulo d, for a given k and g=gcd(k,d) the complete fiber count is <=2H+g; summing over k<=K gives <=2KH+sum_{k<=K}gcd(k,d). The last sum is <=K*tau(d), by gcd(k,d)<=sum_{e|k,e|d}e and counting multiples without an additive unit term. On fixed-rank squarefree d, tau(d)=2^r is a fixed constant. Thus the actual primitive selected harmonic count per d is <=C_r K(H+1), while there are phi(d)~d actual primitive harmonics (uniformly in the fixed rank). In particular the R195 example K(H+1)<=C N^.40 cannot cover even a fixed proportion of the actual harmonics on Q~N^.5978; the fraction tends to zero. This is a precise limit of that covering route, not a lower bound on the true signed discrepancy, nor a claim the amplitudes of the omitted harmonics are large. It explains why summing all rational arcs until the spectrum is covered returns to the full-range Q sqrt(N) Cauchy scale. The new fourth moment gives additional actual amplitude-profile payments but does not yet close that omitted simultaneous square-root region.

## Status

A01-A02 establish a direct original W2 sparse-inner-support payment by switching the varying c into a nonzero integer divisor condition, with exact zero treated separately using the original nonzero congruence. B01 proves a full inverse-additive fourth moment of the actual short polynomial via rational-equality divisor fibers, and B02 returns it to real joint amplitude profiles and arbitrary selected harmonic subsets. B03 quantifies the limitation of R195's rational cover on the actual primitive carrier. The full dense W2 and simultaneous square-root F043 signed correlation remain open. No complete F041 W4/G3/A10/A14/A19/A21 or F043 high-rank/nonclustered/P01/P13/P57/P62 closure. Complete paid Full87 ranks remain 27408/32768. No new external theorem or axiom, Lean edits, compilation, independent kernel replay or formula acceptance. construction_ready=false.
