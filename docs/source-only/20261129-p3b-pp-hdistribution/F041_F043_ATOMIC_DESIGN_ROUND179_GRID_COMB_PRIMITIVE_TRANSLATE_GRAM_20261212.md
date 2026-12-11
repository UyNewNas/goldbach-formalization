# R179 — full shared-slot sectors, translated grid combs and primitive target-translate Gram

Baseline afbbe88770ca8c10df85c1dd68ad4d20e3b2341e (R178), R177/R176/R174/R173/R168/R165/R150/R149/R142/R133. DESIGN ONLY. Preserve frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs. No new external theorem or axiom, Lean edit, compilation or acceptance. Branch head compared with R178 and verified identical before this design.

## A01 Pay full-frequency shared residual-slot sectors using their actual parameter counts

Use the R177–R178 exact decomposition on the original primitive common physical-unit carrier ell=p*q, p,q distinct odd primes, b,b'~D, b!=b', gcd(bb',ell)=gcd(a0*e,bb'*ell)=1, original fixed f,G,e,slots,xi and original reciprocal phases. Write the normalized local slot pair U_r=C_r^0+L_r+J_r with the precise R177 constants and R178 unit masks. In particular |C_p^0|<=C(1_{b'^2=b^2 mod p}+1/p), and J_p,J_q are bounded by an absolute constant on common physical units (ordinary registered Weil plus the exact bounded subtracted constants). The normalized b-only pair has absolute sum over the common nonzero k,y rectangle at most x^eps K Y for each b,b' by R168 A01, whose proof uses just the b-only Weil bound and the nonzero-k divisor count. This bound is independent of the real shifts.

For the mixed component C_p^0*J_q, first partition pairs by equality of their q-slot squared parameter, not by frequencies. On q-shared pairs,
 sum |C_p^0| <= C [#{both p and q shared} + (1/p) #{q shared}]
 <= x^eps D^2/(p*q),
using actual R165/R167/R168 counts (the weighted gcd counts imply the ordinary counts since gcd>=1). Thus on this entire q-shared pair set, the signed integrated mixed component divided by D^2 K Y is O(x^eps/ell). All b-only frequencies are included, without a real shift bound. Similarly J_p*C_q^0 on p-shared pairs, and J_p*J_q on both-shared pairs, are paid by the same absolute argument. The last uses #{both shared}<=x^eps D^2/ell. For arbitrary bounded physical multipliers this absolute estimate remains valid when they multiply the whole b-only pair; no arbitrary selected subset of its Fourier lanes is covered by the absolute physical bound.

At the nominal p_exp=q_exp=.196084005, energy saving .392168010 leaves .009882005 reserve above the local diagnostic demand .382286005. This eliminates the full shared-residual-slot sectors from the mixed terms and the both-shared sector from the double residual, including noncentral frequencies. In subsequent frequency work, partition pairs FIRST; do not subtract selected Fourier pieces from this absolute whole-pair estimate or claim that arbitrary Fourier selections inherit it. The R177 whole constant-constant and L payments and all previous boundary payments remain as recorded.

## A02 All translated q-grid peaks in the true mixed sector, no restriction on k frequency

On the complementary pairs for C_p^0 J_q retain precisely the separated original b coefficients and complete common physical rectangle of R178 (no arbitrary additional b-dependent physical mask). The following estimates also hold for any fixed subset of the full pair carrier. For each b,b' put g=gcd(b,b'), Q0=bb'/g. The b-only pair expansion has actual frequencies alpha=theta_b-theta_b'+A0/Q0, omega=phi_b-phi_b'+B0/Q0 modulo 1 and normalized lane coefficient <=C/D. For fixed B0 the lane multiplicity is <=g, by the exact inverse-residue argument of R173/R178.

Fix any real omega0 and 0<W<=1/(4q). Select any lanes for which ||q(omega-omega0)|| <= q W, with NO restriction on alpha. This is the union of q intervals of radius W around omega0+j/q, j=0,...,q-1. The selection is independent of physical k,y. Since gcd(q,Q0)=1, multiplication by q permutes the B0 grid modulo Q0. The number of selected grid points is <=C(1+Q0 q W), not q*(1+Q0 W). The count follows by looking at the single interval of normalized length 2qW after the permutation, with the actual real shift multiplied by q. Therefore the lane count is <=C(g+D^2 q W) for each b,b'. There is no X,Z restriction. The same argument permits the center to depend on the pair and fixed outer data, if the selection remains independent of physical k,y.

For each lane use the exact physical-unit extension C_p^0 M_p J_q^* from R178. The normalized q-Fourier coefficients of J_q^* are O(1/q) uniformly, and those of the p-unit mask have magnitude <=1 at zero and 1/p at nonzero frequencies. For a one-coordinate interval of length O(L) and arbitrary real phase, splitting the p-frequency zero from the distinct full CRT grid yields the geometric L1 envelope
 H(L)=[L+q+(L+ell)/p] log(2ell).
Use this in BOTH k and y coordinates, without any small-axis bonus. The signed sum of M_p J_q^* times the actual lane exponential is <=C H(K)H(Y)/q. Sum the exact selected lane envelopes, the true normalized b coefficient <=C/D, and |C_p^0|. R178's actual gcd-weight count sum g|C_p^0|<=x^eps D^2/p also bounds sum |C_p^0|. Hence the normalized selected contribution obeys
 |E_comb| <= x^eps (1+D^2 q W)/(D*p*q*K*Y)
  * [K+q+(K+ell)/p] * [Y+q+(Y+ell)/p].
This is one signed-rectangle bound on each actual lane and one genuine grid count; no multiplication of independent cancellation estimates. It covers translated combs, not just the central cell. It is not a bound for unrestricted frequencies; many translates may overlap, and summing their bounds over a covering of the whole circle loses the saving.

At nominal D_exp=.401955995,p_exp=q_exp=.196084005,ell_exp=.392168010,K_exp=.196184005 or .216184005,Y_exp=.392124005 the two brackets are O(K),O(Y) respectively. Thus
 |E_comb| <= x^eps [1/(D*p*q)+D*W/p].
Choose W=x^(-.59), a freely selected proof-design cutoff with strict reserve and W<=1/(4q) for large x. The second term exponent is -.384128010 and the first -.794124005; the local reserve is .001842005. This covers narrow peaks at ALL q-grid frequencies, including noncentral ones. For omega0=0, combine with R178's central strip only by taking its complement within this comb, which is licensed by the arbitrary lane subset bound. In A01's already paid q-shared pairs do not impose these separate frequency selections unless required for another reason. Swap p and q for the other mixed term. This does not pay the dense remaining frequencies outside the strip/comb, does not imply a coverage proportion for actual occupied lanes, and does not pay the one-shared or both-distinct dense J_p J_q sector. Actual unequal slot sizes use the displayed envelope, and all original outer transport and selectable losses remain to be checked. No W4/G3/A10/A14/A19/A21 closure.

## B01 Delete bad high SUBCONDUCTORS, not merely bad whole conductors

Use the literal R178 Full87 cluster at N=2^D0>4, fixed k0=32768, actual squarefree rank r=27409..32768 conductors d, P_N=(N^t1,N^u1) with t1>.5977/32768, u1<.5978/32770, bounded original w(d)=d*lambda_d and reciprocal mass O(1). Let X0=floor(N^.22), M0=floor(N^.000001), and fix the subrank cutoff s0=26000. For an actual squarefree e of any rank s0<=s<=k0 call e bad if some 1<=x,y<=X0, 1<=j<=M0 satisfy e | x*N^j-y. As in R178 the difference is nonzero and has at most C_t1(j+1) distinct cluster prime divisors, by logarithms, even though j grows. Thus at rank s,
 sum_bad_e 1/e <= C_s X0^2 M0^(s+1) N^(-s*t1).
A conservative uniform upper exponent for s>=26000 uses .44+.000001*(32768+1)-26000*(.5977/32768)
 = -.0014802675781250274.
Hence the union over this fixed finite range of subranks has a strict fixed-power reciprocal saving. (Using the actual decreasing exponent s*(alpha-t1) gives a larger reserve; unnecessary here.)

Delete every original high-rank d having ANY bad divisor e of rank at least s0. For fixed e the reciprocal mass of rank-r extensions d=e h is <=C/e by the bounded fixed-order reciprocal symmetric polynomials of the actual cluster, with coprime extension retained or enlarged positively. The union bound proves the same O(N^(-.001480267578125...)) reciprocal mass for deleted whole conductors, up to a fixed constant. R177/R178's actual fixed-d discrepancy bound O_r(N/d) pays this deletion in the true prime-pair source to all-log accuracy. On the exact finite-convolution sectors use the same fixed-d estimate with subpower coefficient multiplicities, and separately pay product N as in R178. Deletion is at whole-conductor source level BEFORE phase or mode masks; it is not a claim of cancellation of an arbitrary subset of primitive characters. This new good set implies the R178 no-collision property for every sufficiently high divisor, including d itself. All previous whole-conductor exceptional deletions may be unioned.

## B02 Nearly scalar Gram on the ACTUAL primitive group

For a remaining d, S(chi)=sum_{x<=X0} a_x chi(x), any complex short coefficients (allowed to depend on d), let E_a(d)=sum_{x<=X0,(x,d)=1}|a_x|^2. Put f_j(chi)=chi(N)^j S(chi), 0<=j<=M0 (or any consecutive shifts with differences <=M0). Primitive inner product means (1/phi(d))*sum_{chi primitive} f conj(g). Unlike R178, analyze this inner product directly. Exact inclusion-exclusion of principal local components, by squarefree CRT, yields
 G_{jl} = sum_{e|d} mu(d/e) phi(e)/phi(d)
   * sum_{x,y<=X0,(xy,d)=1, x*N^(j-l)=y mod e} a_x conj(a_y).
Here negative exponents are in the unit residue group, and the d-unit restrictions stay in every inner sum; characters induced from e are extended by zero on nonunits of d. This is finite character orthogonality and Möbius inversion, not a new distribution theorem.

If rank(e)>=s0, then e>N^(26000*t1)>X0. If j=l, the congruence is exactly x=y; otherwise good-divisor collision exclusion implies no congruence at all (swap x,y if necessary). The large-divisor term is therefore delta_{jl} E_a(d) for every such e. For any smaller e the congruence matrix on the short d-unit carrier has row and column sums <=1+X0/e (N unit). Schur/Cauchy gives its bilinear form <=(1+X0/e) E_a(d), for every j,l. Also phi(e)/phi(d)<=C e/d uniformly (fixed rank and all primes large). Write
 A_d = sum_{e|d} mu(d/e) phi(e)/phi(d)
     = #primitive_chars(d)/phi(d)
     = prod_{p|d}(p-2)/(p-1).
It is 1-O_r(N^-t1), positive. Since rank(e)<=25999 for the small divisors, r-rank(e)>=1410, hence e/d<=N^(-1410*t1). Also X0/d<=N^(-.27) using the conservative d>N^.49. There are at most 2^k0 divisors, a fixed constant. Subtracting A_d delta_{jl} E_a(d) and bounding the small-divisor terms including their subtracted diagonal gives
 |G_{jl}-A_d delta_{jl} E_a(d)|
 <= C_r [N^(-1410*t1)+N^(-.27)] E_a(d).
The strict conservative exponent 1410*(.5977/32768)=.025718902587890627. In particular for every nonzero E_a, the Hermitian Gram matrix satisfies
 ||G/E_a - A_d I||_{2->2} <= C_r (M0+1) [N^(-1410*t1)+N^(-.27)]
 = O_r(N^(-.025717902587890626)).
This follows by absolute row sum (or elementary finite Schur). Thus the actual primitive translates form a two-sided nearly orthogonal system, with both lower and upper bounds, uniform in the true short coefficient support and actual good conductor. This improves the full-group upper-bound-only restriction in R178. For a test B on primitive characters the same synthesis bound gives
 sum_{j=0}^{M0} |<f_j,B>_primitive|^2
 <= (A_d+O_r(N^(-.0257179))) E_a(d) ||B||_primitive^2.
One can choose either sign of the shift range to include the exact target conjugate phase. This is a real Gram result on the original primitive character subset, not replacement of the desired discrepancy by full characters.

## B03 Two-sided phase energy discrepancy for actual short groups

Let mu_d be the positive measure on the unit circle assigning mass |S(chi)|^2/phi(d) at chi(N) for each primitive character. The diagonal Gram in B02 says mu_d(circle)=(A_d+O_r(N^(-.0257189)))E_a. Its nonzero Fourier moments of orders <=M0 are O_r(N^(-.0257189) E_a) by B02 (j=0 or l=0 and symmetry). We now show uniformly for any circular arc I of normalized length w,
 mu_d(I)= A_d*w*E_a(d)+O_r(N^(-.0000005) E_a(d))
 for all sufficiently large N. Endpoint inclusion choices are harmless under the same boundary error.

For clarity, use the elementary Fejer kernel F_M(t)=M^-1 |sum_{l=0}^{M-1}e(lt)|^2, M=max(1,M0), integral one and Fourier support |j|<M. Convolve the arc indicator with F_M; the integral of this trigonometric polynomial against mu_d equals A_d w E_a+O_r(M N^(-.0257189)E_a), by the finite moment estimates and Fourier coefficient magnitudes <=1. Away from a circular distance Delta of the arc boundary its pointwise difference from the indicator is <=integral_{||t||>=Delta} F_M(t)dt <=C/(M Delta), from the elementary sine bound F_M(t)<=C/(M||t||^2). On the boundary neighborhood (at most two arcs of length O(Delta)), use R178 B03's already proved positive phase-local upper bound O((Delta+1/M)E_a), valid on the new good d as well. Therefore the difference in the integrals is <=C(Delta+1/M+1/(M Delta))E_a. Take Delta=M^-1/2. Since M~N^(.000001), and the B02 error has much larger strict reserve, the displayed uniform two-sided discrepancy follows. For unions of a fixed number of arcs use a disjoint partition or sum the errors. This holds for arc choices depending on d and the actual rectangle.

For actual short grouped prime-polynomial S from R173/R176/R178, the labelled factorization bound E_a<=C V_group continues to apply when the actual product support is <=X0. The result also holds for arbitrary complex short coefficients and fixed powers whose full support satisfies the same cutoff. It is a two-sided phase-energy distribution, not merely a count of phase values or an upper majorant. It does NOT control the signed correlation with a long B at one specified target: even a perfectly orthogonal translate family allows B=f_{j0}, concentrating the entire projection energy at j0. That example is an arbitrary test, NOT an assertion that the actual long prime coefficient equals it or a counterexample to F043. To advance the true bulk, must bound the actual long coefficient's projection onto the particular target translate (or directly the signed whole-conductor aggregate) using its arithmetic structure. Do not divide by M0, replace N by an average, or multiply this Gram bound by an unrelated moment. No new complete rank paid.

## Status

New A01 full shared residual-slot and both-shared double residual sectors, A02 genuine translated q-grid thin comb on the original mixed component. Nominal diagnostic local payments only; dense complementary lanes and original scale/outer transport remain. B01 deletion of all high-subconductor collisions with an explicit reciprocal mass bound, B02 exact inclusion-exclusion and two-sided primitive translate Gram, B03 uniform two-sided true short phase-energy discrepancy. Actual fixed target signed long-group correlation, 5360 high ranks (27409..32768), other F043 families and P01/P13/P57/P62 remain open. No complete F041 W4/G3/A10/A14/A19/A21 or F043 closure, no new external theorem/axiom, Lean source, compilation, kernel replay or accepted formula. construction_ready=false.
