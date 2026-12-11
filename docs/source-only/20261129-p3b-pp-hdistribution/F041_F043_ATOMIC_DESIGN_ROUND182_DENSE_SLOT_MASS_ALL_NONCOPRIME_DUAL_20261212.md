# R182 — all noncoprime dual conductor pairs and actual dense slot Fourier mass

Baseline 917859a5a44258a44a3006ea520f6e60d5fa8470 (R181), R180/R179/R178/R177/R176/R175/R168/R167/R150/R142/R133. Branch compare identical. DESIGN ONLY. Preserve frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs. No new external theorem or axiom, Lean edit or acceptance.

## A01 Exact dense Fourier mass of the true distinct-parameter slot product

Retain R175–R181 primitive common-slot carrier ell=p*q with distinct odd primes, b,b'~D, b!=b', actual primitive hypotheses, true phases and common physical-unit rectangle. At one prime p use the actual local T_a(k,y)=p^(-1/2)K(k,a*y;p), U_p=T_a conj(T_a'), with a=-a0/e*(b*q)^(-2), and a' the same with b'. Work on the distinct squared-parameter case a!=a'; the ratio a/a' is a square unit. Use normalized Fourier coefficients with negative signs as R175. Write m(r,s) for the number of unit pairs x,x' with x-x'=r, a/x-a'/x'=s, so Uhat=m/p exactly. We compute its full quadratic mass, not just its uniform Fourier sup.

For r=0 the function x -> (a-a')/x is injective on units, so no distinct ordered collision. For r!=0 let x,x-r be units. Two different such x,z give the same s precisely when
 a/(x*z)=a'/((x-r)*(z-r)).
Equivalently (a-a')xz-a*r(x+z)+a*r^2=0. The partner z is uniquely determined by
 z=a*r*(x-r)/((a-a')*x-a*r).
Exclude x=0,r and x=a*r/(a-a'), three distinct residues. The latter denominator-zero case has no partner since its numerator is nonzero. For all remaining x the displayed partner is neither 0 nor r, and the transformation is an involution by the symmetric collision equation. The fixed points solve (a-a')x^2-2a*r*x+a*r^2=0, with discriminant 4*a*a'*r^2. This is a nonzero square on the actual carrier (a/a' square), hence exactly two distinct roots; neither is among the three excluded residues (substitute in the equation). Thus for each nonzero r the number of ordered distinct collisions is p-5. This case only arises for p>=5. The total number of original unit pairs is (p-1)^2. Summing the diagonal and distinct collision counts gives EXACTLY
 sum_{r,s} m(r,s)^2=(p-1)^2+(p-1)(p-5)=(p-1)(2p-6).
Parseval gives p^-2 sum_{k,y}|U_p(k,y)|^2=(p-1)(2p-6)/p^2.
This is elementary finite arithmetic on the actual square-parameter family, not a generic fourth moment theorem.

On the physical axes the exact Ramanujan evaluation is U_p(0,0)=(p-1)^2/p and U_p(0,y)=U_p(k,0)=1/p away from the origin, as R177. Therefore the actual physical-unit extension M_p U_p has normalized L2 energy
 (p-1)(2p-6)/p^2 - [(p-1)^4+2(p-1)]/p^4 = 1+O(1/p).
On this distinct parameter case R177's C_p^0=A_p=O(1/p) and L_p=O(1/p^2) on units. Its true double-residual extension J_p^*=M_p J_p consequently has normalized L2 energy 1+O(1/p), using triangle in L2, or the bounded physical U_p from ordinary registered Weil. By R178, its normalized Fourier coefficients are O(1/p) uniformly and O(1/p^3) on either additive axis. It follows for sufficiently large p that
 sum_{r,s}|Jhat_p^*(r,s)| >= c*p,
and in fact at least c_1*p^2 Fourier coefficients have magnitude >=c_2/p for absolute positive constants. For the first statement use sum|c|^2<=sup|c| sum|c|. For the second choose c_2 small enough that the p^2 coefficients below c_2/p can contribute at most a small absolute fraction of the L2 energy; the others are bounded above by C/p. This proves genuinely dense local Fourier support even after the actual physical masks and axis subtractions. On the both-distinct actual pair sector the CRT tensor J_p^*J_q^* has normalized Fourier L1 >=c*ell and at least c_1^2*ell^2 coefficients of magnitude >=c_2^2/ell. This is an exact obstruction to treating the whole residual spectrum as a sparse family of Fourier coefficients. It is NOT a lower bound on the signed W4 contribution, on incomplete sums, or on the optimal estimate. Cancellation of the real arithmetic-weighted dense coefficients remains possible. Do not treat this local density as proof that the original F041 claim is false.

## A02 Actual-phase-centered joint grid count, including the previously missing center terms

Retain R181 A01 true b-only lane parameters alpha=theta_b-theta_b'+A0/Q0, omega=phi_b-phi_b'+B0/Q0, Q0=bb'/g, n0=bb'/g^2, A0*B0=c0 mod n0 unit and lane multiplicity <=g. For h|ell choose 0<W_i<=1/(4h) and select the actual physical grid resonances ||h*alpha||<=h W1, ||h*omega||<=h W2, rather than R181's shifted comb centered at the original pair phase. Since h is a unit mod Q0, multiply both numerators by h modulo Q0. Choose lifts near centers -h Q0*(theta_b-theta_b'), -h Q0*(phi_b-phi_b'), with widths Q0 h W1,Q0 h W2. Centers can also be reduced modulo Q0 to absolute magnitudes <=Q0/2. With Delta=|b-b'|, the unwrapped center magnitudes are O(h X Delta/(g ell)), O(h Z Delta/(g ell)), with fixed xi compact positive. Count the nonzero integer products of the two lifts in the one residue class h^2*c0 mod n0, then use signed divisor count and actual fiber multiplicity. The joint lane count is at most
 x^eps g [1+D^2 h^2 W1 W2
 + min(h^2 X Delta/ell,D^2 h) W2
 + min(h^2 Z Delta/ell,D^2 h) W1].
This is uniform in actual real shifts with polynomially bounded original scales. The two center terms arise from product variation; they cannot be omitted for a comb centered at zero physical phase. The wrapping bound is an upper envelope for each center separately, not a new change to the real exponential. Apply the R181 exact rectangle estimates to selected lanes as before: for mixed C_p^0 J_q use h=q, and double residual h=ell; multiply the bracket by (K+h)(Y+h)/(KY D ell) after actual weighted gcd count (replace Delta by C D for full pair set). This gives a valid additional gate for physical grid resonances. It is not claimed to improve every earlier one-direction strip or translated comb payment. In particular arbitrary full-band covering does not meet the required energy budget by absolute lane summation. A01 indicates why a sparse-coefficient shortcut cannot suffice in the dense both-distinct sector. Noncentral dense actual spectral correlation, other original scales and W4/G3/A10/A14/A19/A21 remain open.

## B01 All shared-prime dual Gram entries, retaining actual shifted-product arithmetic

Use R181 B01's true Full87 high-rank primitive shell d~Q, N=2^D0>4, fixed k0=32768, literal bounded w(d)=d*lambda_d, actual squarefree rank r=27409..32768, cluster P_N=(N^t1,N^u1), t1>.5977/32768, u1<.5978/32770. Actual fixed-order reciprocal symmetric polynomials of the cluster are bounded (R133). Use the same exact grouped rough multilinear rectangle and Abel transfer of R173/R176/R181, short x<=A,long y<=B, AB<=C N, squared coefficient energies E_a,E_b <=C V_A,C V_B, V_A V_B<=C N. The short group is nonempty and supported on products containing an odd prime >H; hence xy!=N for EVERY positive integer y, including the enlarged integer long interval used in Cauchy. This condition is essential for the following pointwise bounds; if the chosen actual short group includes other supports that can divide N, separate those exceptional short indices before using this proof. No payment of unspecified other supports is asserted.

Define F_d(x,y)=w(d)T_d(x,y), where T_d is the literal primitive product of local T_p(x,y)=1_{xy=N mod p}-1_{p does not divide xy}/(p-1). At nonunit x or y a local factor is zero. For every actual x with nonzero a_x and every y<=B, xy-N is nonzero of magnitude <=C' N. The number of distinct cluster primes dividing it is at most C/t1, by the product of distinct primes >N^t1. All other cluster primes have |T_p|<=1/(p-1). Consequently
 sum_{p in P_N}|T_p(x,y)|<=C_r,
uniformly on this actual carrier; the constant comes from bounded reciprocal prime mass and the bounded number of true shifted hits. In fact the elementary symmetric sums of products of the |T_p| over distinct primes are bounded at each fixed rank by powers of this total. For any fixed p define
 L_p(x,y)=sum_{d~Q,p|d} |F_d(x,y)|.
Since |w(d)|<=C and all d squarefree of fixed rank, expanding the remaining r-1 primes and enlarging positively to the whole cluster gives
 L_p(x,y)<=C_r |T_p(x,y)|.
This uniform estimate holds even on arbitrary whole-conductor subsets (e.g. the R179 good set); no independence between d and x,y assumed. Likewise sum_{d~Q}|F_d(x,y)|<=C_r. For fixed y and p, if p|y all rows vanish, otherwise xy=N mod p imposes a unique x residue. Counting positive x<=A gives
 sum_{x<=A}|T_p(x,y)| <= C(A/p+1).
We may restrict x to the actual short coefficient support, which only decreases this positive sum.

In the exact dual Cauchy square of R181, the selected additive contribution of all pairs d,d' with gcd(d,d')>1 is
 E_b * sum_{y<=B} sum_{x,x'} a_x conj(a_x') sum_{d,d':gcd>1} F_d(x,y) conj(F_d'(x',y)).
The selected Gram need not be positive; bound its absolute value. At each y majorize the absolute conductor-pair sum by
 sum_{p in P_N} L_p(x,y)L_p(x',y)
 <= C_r sum_p |T_p(x,y)||T_p(x',y)|.
The first inequality is the positive union bound over common primes, counting overlaps at most r times but without discarding any entry. The resulting nonnegative symmetric matrix in x,x' has absolute row sum, for each x of the actual support,
 <= C_r sum_p |T_p(x,y)| (A/p+1)
 <= C_r (1+A N^(-t1)).
Apply elementary finite Schur (or 2|a_x a_x'|<=|a_x|^2+|a_x'|^2). Sum y and multiply E_b. This proves the bound on the actual additive dual-square sector:
 E_non_coprime^(2) <= C_r E_a E_b B (1+A N^(-t1)).
Using E_a E_b<=C N and AB<=C N, the normalized envelope relative to N^2 is <=C_r [1/A+N^(-t1)]. For A>=N^gamma with fixed gamma>0 this is power-small, uniformly on the parent dyadic box and actual Abel prefixes; all selectable fixed power losses can be absorbed if needed for other verified subpower coefficient energy bounds. No large-gcd cutoff is required. It includes same conductor, all small and large common prime subsets, all target-hit relationships, and every true character mode because it uses the exact primitive kernel. The result is stronger than R181 B03 on this actual support. In the R172 rough group, any selected nonempty short product of factors >H has parent scale >=c H and every actual product contains an odd prime; therefore a fixed gamma<epsilon0 suffices. This also permits group choices beyond R179's X0 cutoff provided AB<=C N and actual coefficient energies are verified. This does not bound an arbitrary individual term of a signed Fourier or character-mode mask. It is a payment of a sector of the SAME dual square, not a separate original discrepancy or independent saving to multiply by a previous estimate.

## B02 Also remove close short indices on the remaining coprime conductor sector

Retain the same actual support. For each y, the absolute sum over all d of F_d(x,y) is O(1) from B01. Thus even with the restriction gcd(d,d')=1 the absolute summed pair kernel is O(1) for each x,x'. Restrict to |x-x'|<=L with L>=1; include equality. The absolute row count on the actual integer short support is O(1+L). Schur gives the selected additive dual-square bound
 E_near^(2) <= C E_a E_b B(1+L).
Relative to N^2 this is <=C(1+L)/A. For L<=A N^-delta, A>=N^gamma, fixed delta,gamma>0, this is all-log small in the full original target square budget. This includes the diagonal x=x' on the coprime sector, which is different from the same-conductor block. The noncoprime sector is partitioned out FIRST, so these estimates can be added within the actual square without double counting. No arbitrary physical mask or unverified prime distribution input.

## B03 Exact remaining obligation

On the above true rough grouped support, the remaining actual dual Gram form now involves ONLY gcd(d,d')=1 and |x-x'|>L. R181 B02 proves exact complete-period mean zero on all these pairs, but the y interval B is in general short relative to dd'~Q^2. The elementary O(1) per row incomplete remainder gives the earlier insufficient envelope. B01's positive union bound cannot yield a saving for coprime d,d' because no common p is available. The pointwise full absolute kernel bound O(1) gives at best row sum O(A) after summing x', yielding square envelope of order E_a E_b BA=O(N^2) on dense parent boxes, without the strict logarithmic saving. This is an upper-envelope obstruction, not a lower bound on the actual signed sum. The true fixed target remains unchanged. A new signed estimate of this coprime shifted-product correlation is necessary; no claim of complete high-rank payment. Other mixed/large smooth-radical and nonclustered consumers remain open. The complete paid rank count is unchanged 27408/32768 for the specified cluster. Abel transfer of the desired final estimate is valid only after all additive sectors of the Cauchy square are controlled.

## Status

A01 proves exact local distinct-parameter quadratic mass and genuinely dense physical masked residual Fourier coefficients; A02 provides correct actual-phase grid-count gate with center terms rather than extending a phase-centered count without them. Dense signed F041 remains open. B01 pays every noncoprime conductor pair in the genuine fixed-target dual square on actual verified odd-prime short support; B02 also pays close short indices in the remaining coprime sector. The remaining coprime far-short-index signed incomplete CRT average is not established. No full F041 W4/G3/A10/A14/A19/A21 or F043 high-rank/nonclustered/P01/P13/P57/P62 closure. No new external theorem/axiom, Lean edit, compilation, independent kernel replay or formula acceptance. construction_ready=false.
