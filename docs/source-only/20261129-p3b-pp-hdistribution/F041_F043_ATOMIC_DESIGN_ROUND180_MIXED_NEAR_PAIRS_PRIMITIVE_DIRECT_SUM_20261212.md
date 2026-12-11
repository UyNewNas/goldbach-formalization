# R180 — unrestricted near-pair mixed sectors and simultaneous primitive short-support operator

Baseline f2fef50e9419f9d8bfb723bf17b9700e6131ec75 (R179), R178/R177/R176/R175/R168/R167/R150/R142/R133. Branch compare returned identical. DESIGN ONLY. Preserve frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs. No new external theorem/axiom, Lean edit or acceptance.

## A01 Joint near-pair and large-gcd count for actual mixed components

Retain exactly R177–R179 primitive common-slot physical-unit carrier ell=p*q, p,q distinct odd primes, b,b'~D, b!=b', gcd(bb',ell)=gcd(a0*e,bb'*ell)=1, fixed true outer data and xi, original reciprocal real phases. R177 exact local decomposition U_p=C_p^0+L_p+J_p has |C_p^0|<=C(1_{b'^2=b^2 mod p}+1/p) and |J_q|<=C on the common physical units. R168 A01 gives absolute physical sum of the original normalized b-only pair <=x^eps KY, with its actual phases, including arbitrary bounded physical multipliers, from ordinary Weil and nonzero-k multiple counting. This is a bound on the WHOLE pair kernel, not arbitrary Fourier selections.

For 1<=H<=C D and G0>=1, select distinct pairs with |b-b'|<=H and g=gcd(b,b')>=G0. Write b=g*u,b'=g*v, u,v positive coprime integers; g<=H on this selection. For each fixed g, the unrestricted count is O(D H/g^2), by counting nonzero differences |u-v|<=H/g and then u. For the actual p-shared subset, p divides u-v or u+v because gcd(g,p)=1. In the difference case count nonzero multiples of p in [-H/g,H/g], then u; in the sum case count positive multiples in [1,C D/g], then nonzero differences in [-H/g,H/g]. Each yields O(D H/(p*g^2)), with no plus one in the count of nonzero multiples. This is the genuine count underlying R167 A01, retained before summing g. Summing g>=G0 by sum g^-2<=C/G0 gives
 #selected <= C D H/G0,
 #selected with p shared <= C D H/(p G0).
The inequalities remain valid if the selected set is further restricted, e.g. exclude q-shared pairs already paid in R179. No independence of near-pair, gcd and slot conditions is asserted.

Therefore sum_selected |C_p^0|<=C D H/(p G0). Apply the R168 absolute physical estimate to the SAME actual pair and bounded J_q. The entire normalized signed mixed contribution on this selection satisfies
 |E_mix(H,G0)| <= x^eps H/(D p G0).
For J_p*C_q^0 interchange p,q. This is a full-frequency estimate on these exact mixed components, with arbitrary bounded physical multipliers and no upper bound on X+Z. It includes pairs with unequal p parameters, and is not a bound on all of U_p U_q (in particular no extra 1/p is available for the generic J_p J_q term).

Nominal D=.401955995, p=q=.196084005, target energy saving .382286005. A sufficient scale gate is H/G0 <= x^(.215754000-delta) for fixed positive delta. With H=x^.215 and G0=1 the saving is .383040000, local reserve .000754000. For H of order D and G0=x^.19, the saving is .386084005 with reserve .003798000. The latter is consistent with R168, which treated large-gcd physical selections; the combined gate and whole mixed C_p^0 (including its unequal-parameter 1/p part) and wider near-modulus application here are the point. At H=x^.215 the physical near-pair selection is wider than the nominal .196084005 near scale used for the earlier R167 shared-parameter estimate, and no real-shift hypothesis is used for this component. These are local diagnostics only. Actual other slot sizes use the exact gate, and selectable losses/outer budget require checking. In particular the vast far small-gcd pair region can remain. A01 must be applied on a disjoint physical pair partition BEFORE selecting b-only frequencies (R179 A02/R178); previous overlapping frequency selections cannot be added as disjoint payments. Full J_p J_q, mixed far noncentral spectrum, other outer strata and W4/G3/A10/A14/A19/A21 remain open.

## B01 Simultaneous primitive synthesis on independent short coefficient vectors at every target shift

Use R179 B01's actual good high-rank Full87 conductor set: N=2^D0>4, r=27409..32768, P_N=(N^t1,N^u1), t1>.5977/32768, u1<.5978/32770, actual squarefree d with bounded literal w(d)=d*lambda_d. X0=floor(N^.22), M0=floor(N^.000001), s0=26000. Every divisor e|d with rank(e)>=s0 has no collision x*N^j=y mod e for 1<=x,y<=X0, 1<=j<=M0. R179 already pays the excluded whole-conductor reciprocal mass on the actual source. This round uses the same good set; do not pay it again.

Define the index set I_d={(j,x):0<=j<=M0, 1<=x<=X0, gcd(x,d)=1}. For independent arbitrary complex coefficients c_{j,x}, define
 S_c(chi)=sum_{(j,x) in I_d} c_{j,x} chi(N)^j chi(x)
on actual primitive characters. R179 B02 fixed the SAME short vector for all j; here allow every short vector c_{j,.} to vary independently and derive a single operator estimate on the entire indexed direct sum. Use the normalized primitive Gram entries
 H_{(j,x),(l,y)}=1/phi(d) sum_{chi primitive} chi(N)^(j-l) chi(x) conj(chi(y))
 =sum_{e|d} mu(d/e) phi(e)/phi(d) 1_{x*N^(j-l)=y mod e}.
This is exact squarefree character inclusion-exclusion on d-units; negative powers interpreted in the unit group. For rank(e)>=s0, e>X0 and good-divisor collision exclusion imply the congruence matrix on I_d is exactly identity. For smaller divisors, each fixed (j,x) and l allows at most 1+X0/e possible y, and the same column count holds by inversion of the unit power of N. Hence its operator norm is <=(M0+1)(1+X0/e) by finite Schur. The matrix is symmetric as the congruence is equality of x*N^j and y*N^l modulo e.

Put A_d=prod_{p|d}(p-2)/(p-1), as in R179. Subtract A_d I. The high-divisor terms vanish exactly, and phi(e)/phi(d)<=C_r e/d. Since every remaining small e has rank<=25999, e/d<=N^(-1410*t1) and X0/d<=N^(-.27). The number of divisors is a fixed constant (r fixed, not growing with N). Thus
 ||H-A_d I||_{op} <= C_r (M0+1) [N^(-1410*t1)+N^(-.27)]
 <= C_r N^(-.025717902587890626).
Consequently the actual primitive simultaneous synthesis is two-sided:
 (A_d-err) sum_{j,x}|c_{j,x}|^2
 <= (1/phi(d))sum_{chi primitive}|S_c(chi)|^2
 <= (A_d+err) sum_{j,x}|c_{j,x}|^2.
For large N A_d~1 and the lower bound is positive. No d-dependent coefficients are forbidden in this statement, provided the original short support is maintained. This is stronger than a Gram estimate for the M0+1 translates of one common short polynomial; it controls the full simultaneous direct sum without an extra factor X0 in the error. The improvement uses Schur on the actual congruence matrix rather than entrywise estimates followed by a row sum over all X0(M0+1) indices.

By taking the adjoint, for every test B on primitive characters,
 sum_{j,x in I_d} |(1/phi(d))sum_{chi primitive} chi(N)^j chi(x) conj(B(chi))|^2
 <= (A_d+err) (1/phi(d))sum_{chi primitive}|B(chi)|^2.
Either sign of the shift range is available, with maximal shift difference <=M0. In particular the fixed original target conjugate phase is present at j=-1 when using the negative range. On an actual R176 Abel prefix rectangle the short group can be the true product polynomial supported up to X0, and B the conjugate of the actual remaining long group. This supplies control of the joint short-coefficient projection, not merely the projection of a single prechosen vector.

## B02 Exact limitation of this operator for the actual long-group fixed target

For a fixed rectangle let a_x be the actual short grouped coefficient vector, independent of d, with E_a=sum |a_x|^2<=C V_A by labelled prime factorization. Let B(chi) be conjugate of the remaining actual group polynomial with parent product scale P_B, rectangle volume V_B, coefficient energy O(V_B) as R173. Retain actual primitive shell Q<=d<2Q and w(d). Use the B01 adjoint bound and Cauchy first on the short vector and then across conductors (their count O(Q) by actual reciprocal mass). For the single exact target shift, the resulting bound is
 |sum_{good d} w(d)/phi(d) sum_{chi primitive} conj(chi(N)) S_A(chi) conj(B(chi))|
 <= C sqrt(Q E_a) * [sum_{good d}(1/phi(d))sum_{chi primitive}|B(chi)|^2]^(1/2)
 <= C log^C N sqrt(E_a (P_B+Q^2) V_B),
by registered primitive large sieve on the actual long group. This proof does not replace the single target by a mean over j. On boxes V_A V_B~N, Q~N^.5978 it still gives the barrier Q sqrt(N)=N^1.0978, exactly the loss already identified in R174. The stronger simultaneous isometry by itself does not make the actual fixed-target long projection small; a test vector equal to one particular translated short character basis vector is consistent with near-isometry and concentrated energy. That is a limitation of the general operator estimate, not a claim that the actual long group equals the artificial test or a counterexample to F043. No cancellation of the actual sign pattern, no additional complete rank paid.

## B03 Improved two-sided arc discrepancy by integrating the Fejer tail with actual local energy

For a true short S(chi) as R179 B02, define the positive primitive target phase measure mu_d, with weights |S(chi)|^2/phi(d) at chi(N). R179 supplies moments muhat_d(j)=A_d E_a(d) at j=0 up to O_r(N^(-.025718902587890627) E_a(d)), and O_r(N^(-.025718902587890627) E_a(d)) for 1<=|j|<=M0. R178 B03 supplies the genuine positive arc upper bound mu_d(I)<=C(|I|+1/M) E_a(d), M=M0, also on the R179 good set. Improve R179's M^-1/2 discrepancy using this local upper bound rather than a uniform tail cutoff.

For a circular arc I, convolve its indicator with the nonnegative Fejer kernel F_M(t)=M^-1 |sum_{l=0}^{M-1} e(lt)|^2, integral 1 and Fourier support |j|<M. The integral of that convolution against mu_d is A_d |I| E_a(d)+O_r(M N^(-.025718902587890627) E_a(d)), by finite moment bounds and the elementary coefficient bound <=1. At a point a circular distance s>0 from the endpoints, the pointwise difference between the convolved indicator and the actual indicator is <=min(1,C/(M*s)), by F_M(t)<=C/(M||t||^2). Points within 1/M of the endpoints have total energy O(E_a/M) by the actual phase-local bound. On the successive distance rings 2^k/M<=s<2^(k+1)/M up to s<=1/2, the energy is <=C (2^k/M)E_a (cover by boundedly many arcs around the endpoints), and the pointwise discrepancy <=C 2^-k. Each ring thus contributes O(E_a/M); there are O(log(2M)) rings. Empty/full arcs are immediate; atoms exactly at an endpoint are included in the first bound, so endpoint conventions cause no issue. Therefore
 mu_d(I)= A_d |I| E_a(d) + O_r((log(2M)/M + M N^(-.025718902587890627)) E_a(d)).
For M=floor(N^.000001), this gives O_r(N^(-.000001) log N E_a(d)), or O_r(N^(-.0000009) E_a(d)) for large N, uniformly in arcs and the actual short coefficient vector. This strictly improves R179's N^(-.0000005) remainder, using only elementary finite Fourier identities and already proved local energy upper bounds. It is not a pointwise signed target estimate. The improved energy distribution does not remove the fixed-target concentration diagnosed in B02. R176 smooth Abel transfer remains valid on actual true rough sector where its hypotheses hold; other long and mixed sectors and original consumers remain open.

## Status

A01: full-frequency mixed component on the actual joint near-pair/large-gcd region, with explicit nominal scale gate and no real-phase upper bound. B01: near-isometry on all independent short coefficient vectors at all retained target shifts in the actual primitive group. B02: direct transport to the genuine fixed-target expression still gives the precise Q sqrt(N) obstruction; no false division by shift count. B03: sharpened two-sided actual phase-energy arc discrepancy. No complete F041 W4/G3/A10/A14/A19/A21 or F043 actual high ranks/nonclustered/P01/P13/P57/P62 closure. Complete paid Full87 rank count remains 27408/32768 (5360 high ranks). No new external theorem/axiom, Lean edits, compilation, independent kernel replay or accepted formula. construction_ready=false.
