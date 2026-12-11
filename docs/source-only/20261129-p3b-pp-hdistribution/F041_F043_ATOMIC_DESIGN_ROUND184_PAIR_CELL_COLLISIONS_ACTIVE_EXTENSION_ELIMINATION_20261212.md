# R184 — exact inverse-graph cell collision bound and active-conductor extension elimination

Baseline 156b9f4c3ef2c94d0402c8fdd99bda95aca7dbeb (R183). Branch compare identical. DESIGN ONLY. Frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs unchanged. No new external theorem, axiom, Lean edit or acceptance.

## A01 Actual pair-lane grid collisions on the coprime squarefree subcarrier

Retain R183 primitive common-slot carrier ell=p*q with distinct odd primes, actual reciprocal real shifts, common physical rectangle of sizes O(K),O(Y), and normalized b-only pair lanes. For this calculation restrict to actual distinct coprime squarefree b,b'~D with gcd(bb',ell)=gcd(a0*e,bb'*ell)=1. Thus Q0=n0=bb' is squarefree and comparable to D^2, and by the exact inverse graph R149/R174/R181 the lane numerators (A,B) run on AB=c0 mod Q0 with unit c0 and unique original lane per graph point (CRT determines each original unit variable). Each coordinate is a unit and uniquely determines the other. This is a subcarrier only; do not extrapolate to arbitrary powerful b or nontrivial gcd.

Use R183 A02 nearest real frequency cells of modulus h|ell, h>1, with exact actual pair-dependent real shifts and deterministic ties. Let n_rs be the number of all actual lanes assigned to cell (r,s). Two distinct lanes in one cell have nonzero signed differences a,beta modulo Q0, with integer representatives |a|,|beta|<=Q0/h (up to a fixed endpoint constant). Both differences are nonzero since the original graph is injective in each coordinate. This conclusion does not round any real phase: differences of the two real frequencies cancel the same exact pair phase and two frequencies in a cell differ on the circle by at most 1/h.

For a fixed difference a,beta, the two graph equations are AB=c0 and (A+a)(B+beta)=c0 modulo Q0, giving
 beta*A^2+a*beta*A+a*c0=0 mod Q0
after multiplying by A and using B=c0/A. At a prime v|Q0, if both differences vanish there are at most v solutions, if exactly one vanishes there are no unit solutions, otherwise the polynomial is nonzero of degree two and has at most two roots. Squarefree CRT bounds the actual distinct collision multiplicity by 2^omega(Q0)*gcd(a,beta,Q0). For H0=C Q0/h, summing over nonzero signed differences gives
 sum_{0<|a|,|beta|<=H0} gcd(a,beta,Q0)
 <= C H0^2 sum_{d|Q0} phi(d)/d^2
 <= C H0^2 tau(Q0).
Here use gcd(a,beta,Q0)=sum_{d|a,beta,Q0} phi(d) and the nonzero multiple count with no additive unit term. The original diagonal lane count is phi(Q0)<=Q0. Thus
 sum_{r,s} n_rs^2 <= x^eps [Q0+Q0^2/h^2].
This is the actual pair-lane occupancy second moment, not R164's collision count for single-b lanes across parameter classes. The same upper bound holds for any preselected subset of these lanes by positivity. The count does not assert cancellation of their signed weights.

## A02 Transport to R183 projected Taylor arrays and precise failed full-frequency budget

In R183 A02 every lane coefficient has modulus <=C/D and the exact Taylor offset factors for degree i,j are bounded by pi^(i+j)/(i! j!), since |delta_1|,|delta_2|<=1/(2h). The actual block-origin phases have modulus one. A01 therefore gives, for every actual block and selected lane subset,
 ||P_h C_ij||_2 <= ||C_ij||_2
 <= x^eps sqrt(1+D^2/h^2) * pi^(i+j)/(i! j!).
The bound is on the actual weighted Taylor array, with the original real shifts and coefficient phases retained. Summing factorial weights and applying the exact R183 projection transport on the double-residual component h=ell yields at most
 x^eps h sqrt(KY) sqrt(1+D^2/h^2)
per pair on nominal scales K,Y<=h, since the common rectangle meets O(1) aligned blocks. This bound applies to the full dense lane family on this subcarrier. In the original normalization D^2 KY, summing at most O(D^2) pairs leaves the factor x^eps h/sqrt(KY)*sqrt(1+D^2/h^2). At nominal D_exp=.401955995,h_exp=.392168010,K_exp=.196184005,Y_exp=.392124005, the dominant exponent is D_exp-(K_exp+Y_exp)/2=.107801990 (long K gives .097801990). This fails even to beat the R168 O(1) absolute physical envelope, let alone the required energy saving .382286005. This is an explicit failed upper-bound route, not a lower bound on the signed energy.

There is a further exact unweighted variance diagnostic. On the FULL lane graph, each single-coordinate cell marginal is phi(Q0)/h+O(tau(Q0)) uniformly: one counts units in an arc of length Q0/h on the original integer grid by finite Mobius inclusion-exclusion, retaining the actual real shift. The same holds for B by its unit permutation. Define P_rowcol to remove ordinary row and column means on the h by h arrays (the R183 physical-unit projection P_h removes at least these modes). For the unweighted full array n,
 ||P_rowcol n||_2^2 = sum n_rs^2 - phi(Q0)^2/h^2
   - (1/h)sum_r (row_r-phi(Q0)/h)^2
   - (1/h)sum_s (col_s-phi(Q0)/h)^2.
This follows by orthogonal decomposition into constant, row-only, column-only and doubly centered parts. The last two subtracted terms are O(tau(Q0)^2). Thus an improvement of the unsigned collision estimate requires a genuine near-main-term estimate for the joint cells; uniform marginals do not imply this. Moreover the actual C_ij weights, block-origin phases and offsets are not the unweighted array. No cancellation of weighted projected variance follows from the marginal identity. Keep R183's real weighted projection obligation or use another legitimate signed method. General nonsquarefree/gcd carrier, outer transport and W4/G3/A10/A14/A19/A21 remain open.

## B01 Exact reduction of the R183 high-active centered expansion to active moduli only

Retain the actual Full87 rank r=27409..32768, k0=32768, target N=2^D0>4, true shell d~Q, squarefree conductors from P_N=(N^t1,N^u1), t1>.5977/32768, u1<.5978/32770, literal bounded nonnegative w(d)=d*lambda_d. One may use any actual whole-conductor subset fixed before the x,y sums (including the R179 good set); previous bad-conductor removal is not repeated. As R182/R183, actual grouped short support x<=A consists of positive odd prime-products containing an odd prime; hence xy-N!=0 for EVERY positive y<=B, with AB<=C N. Actual coefficient energies E_a E_b<=C N. The short-scale assumption A>=N^gamma for fixed gamma>0 ensures prior R182 noncoprime payment. The R183 primitive-to-centered conversion, low-active bound and near-index deletion are retained, without paying them twice.

Consider the exact remaining high-active expansion of R183 B02, with L=l*l'>L0, l|d,l'|d', gcd(d,d')=1, |x-x'|>L_near, and (x,d)=(x',d')=1. Its coefficient in the row correlation is
 mu(d/l)mu(d'/l') w(d)w(d') * l*l'/(d*d')
 * [C_{l,l'}(x,x';B)-B_int/(l*l')].
Here B_int=floor(B) and C counts both actual congruences. For coprime l,l' and unit x,x' at the relevant active primes, B_int/(l*l') is the exact complete density contribution. We now extend the expansion with controlled error before summing the complementary conductor factors. Do not treat arbitrary subterms of the signed expansion as already paid by an unrelated bound on the original primitive kernel.

First drop the x-unit restrictions at the FULL d,d' level but retain active unit conditions (x,l)=(x',l')=1 for now. To bound the difference of the raw-hit part, sum absolute expansion terms for a fixed x,y. The full positive expansion per d is w(d)*prod_{p|d}(1_{p|xy-N}+1/p). The sum of the local positive factors over the cluster is O(1) by the true nonzero shifted product and reciprocal mass, as R183 B03. If a removed d contains p|x, its positive local factor is exactly 1/p since N is a unit there. Summing p|x (there are O(1/t1) cluster primes) and the other fixed-rank primes by bounded reciprocal/hit mass proves O(N^-t1) for the total affected one-row raw kernel. Multiply by the other row's O(1) absolute total. This remains true under the high-active selection and any pair/short-index restrictions by positivity. For the density part each absolute term after cancellation of l*l' is w(d)w(d') B_int/(dd'), and there are at most 2^(2r) divisor pairs. Sum over d containing p|x and use actual bounded reciprocal extension mass O(1/p); the other row reciprocal mass is O(1). Thus the density error is also O(B N^-t1) per fixed x,x'. By (sum_x |a_x|)^2<=A E_a and the outer E_b, the change of dual square is O(E_a E_b A B N^-t1)=O(N^(2-t1)).

Second replace gcd(d,d')=1 by gcd(l,l')=1, allowing original conductors to overlap outside the active coprime pair. This creates a positive majorant error that must be bounded anew in the centered expansion. At each y the total raw absolute expansion terms containing a given conductor prime p are <=C_r(1_{p|xy-N}+1/p), by the same actual fixed-rank extension argument. Sum over all shared p by a union bound as in R182, but using THESE positive local factors rather than primitive kernels. For fixed y the sum of 1_{p|x'y-N}+1/p over x'<=A is O(A/p+1) (if p|y the hit term is zero). On each actual short x the sum over p is O(1). Therefore Schur over actual x,x' and summing y gives raw shared-conductor error <=C E_a E_b B(1+A N^-t1). For the density part, after canceling l*l', the absolute total of pairs sharing a given p is <=C B/p^2 by the actual extension reciprocal mass in BOTH d,d', including their fixed number of divisor choices. Sum p to get O(B N^-t1) using sum 1/p=O(1). Thus density error <=C E_a E_b AB N^-t1. These bounds justify the extension in the SAME high-active centered expansion; retain active coprimality and active unit conditions in each newly added term, so its density remains the actual CRT density. No cancellation between raw and density errors is assumed. The total normalized error is O(1/A+N^-t1), all-log small under A>=N^gamma.

We have eliminated all dependence on the complementary d,d' factors except their coefficients, with a genuine fixed power error. This is not an assertion that an arbitrary mask on the original primitive sum is harmless.

## B02 Exact collapsed active weights and full-rank combinatorial identity

For each actual squarefree active modulus l of rank s<=r define
 c_l=l sum_{d~Q, l|d} w(d)/d,
where the same fixed whole-conductor subset and rank r are used. The c_l are nonnegative, independent of x,x',y, and uniformly bounded by C_r by the literal bounded w and actual fixed-order reciprocal extension mass. Since d is squarefree and rank fixed, mu(d/l)=(-1)^(r-s). Therefore after B01 the entire high-active centered dual row correlation becomes exactly
 sum_{l,l': gcd(l,l')=1, ll'>L0, (x,l)=(x',l')=1}
 (-1)^(omega(l)+omega(l')) c_l c_l'
 [C_{l,l'}(x,x';B)-B_int/(ll')].
The original near-index restriction and outer actual a_x, a_x', E_b remain. The sign follows from 2r-s-s' and cannot be removed. This identity is exact for the extended expression; B01 accounts for the difference from the actual R183 expression. It removes all original conductor extension variables from the dense correlation. The new active coefficients are not arbitrary bounded replacements and must be retained.

For the special case of the COMPLETE rank-r family, without shell or other whole-conductor restrictions, there is an additional exact identity from the literal lambda_d of the frozen Full87 source. Let q range over rank k0 products of distinct cluster primes and lambda_d=sum_{q:d|q} 1/q. Since w(d)=d*lambda_d, reverse the two finite sums:
 c_l=l sum_{d rank r, l|d} lambda_d
     = binom(k0-s,r-s) * l * lambda_l.
Indeed for each q containing l, the number of intermediate rank-r divisors d is exactly binom(k0-s,r-s). For shell-restricted or good-subset conductors the binomial multiplicity is replaced by the actual number of admissible intermediate divisors, not asserted constant. This exact rank extension identity is consistent with earlier rank triangular identities and is not a new paid full rank.

On the illustrative A<=C N^.22, L0=N^.77 and l,l'<=C N^.5978, every remaining active l,l' must exceed c N^.1722. Since the active primes are <N^u1, the active ranks must be at least floor(.1722/u_max)+1 up to constant-bound endpoint losses; a safe statement for sufficiently large N is omega(l),omega(l')>=9439 (9438*u_max<.1722). This constrains the actual high-active carrier but does not show that its signed main densities or hits are small. The earlier R183 total active rank <=42000 payment remains valid. Keep the exact centered bracket: a bound for raw hits alone is not a proof of the high-active correlation. If removing large shifted gcd from raw hits as R183 B03, retain all corresponding density terms; equivalently use the full bracket here and partition its raw part separately.

## B03 Precise next signed estimate, no assertion of full closure

For a single actual rough parent box, let a_x be the real short coefficient and let E_b be the long coefficient squared norm. The remaining required bound on the collapsed coprime high-active centered form with the original far-x restriction is o(N^2) with arbitrarily large logarithmic savings after multiplying by E_b (uniform through the bounded Abel measure of R176). B01-B02 provide an explicit simpler coefficient supplier and remove the two original conductor complement summations. Neither a bound on each bracket by one nor an absolute sum of all c_l c_l' is sufficient in the dense high-active range. The absolute whole-kernel envelopes already stop at order N^2 as R182. No cancellation of the actual alternating active-rank weights against the fixed-target incomplete CRT remainder is established here. The simplification applies only to the verified true short support and coefficient energies, not to every mixed or smooth-radical sector. Other original F043 consumers remain open.

## Status

A01-A02 establish the true pair-lane grid collision estimate and exact marginal variance identity on the coprime squarefree subcarrier, and explicitly test the resulting weighted Taylor projection bound: it fails the dense F041 budget. B01-B02 rigorously eliminate complementary conductor factors from the actual high-active centered dual form with power-small extension errors and identify the exact collapsed literal coefficient, including the full-rank binomial specialization. B03 records the outstanding signed fixed-target CRT remainder. Neither F041 W4/G3/A10/A14/A19/A21 nor F043 high ranks/nonclustered/P01/P13/P57/P62 closed. Complete paid Full87 rank count remains 27408/32768. No new external theorem/axiom, Lean edits, compilation, independent kernel replay or accepted formula. construction_ready=false.
