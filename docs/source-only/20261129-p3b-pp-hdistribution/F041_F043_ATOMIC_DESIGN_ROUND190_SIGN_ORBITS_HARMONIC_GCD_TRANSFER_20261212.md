# R190 — exact sign-orbit reduction and all-harmonic common-factor transfer

Baseline a9ee217edf8ddfb60b435a456c4dac8df24078ae (R189), branch compare identical. DESIGN ONLY. Frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs unchanged. No new external theorem, axiom, Lean edit or acceptance.

## A01 Exact even-character projection on the original slot matrices

Keep R175–R189 actual primitive common-slot carrier ell=p*q distinct odd primes, b,b'~D, original unit hypotheses, actual reciprocal real phases, common physical unit rectangle, original separated b-only factors V_b(k,y). At p, F_b(z)=p^(-1/2)K(1,beta*b^(-2)*z;p), z=ky unit. The full local matrix U_p(b,b';z)=F_b(z)conj(F_b'(z)) is invariant separately under b -> -b and b' -> -b'. The equality indicator and corrections C_p^0,L_p of R177 depend only on the two squared parameters (the explicit cases equal or unequal), hence have the same separate invariance. Subtracting the principal Mellin mode m_p as R188 preserves it, as does deleting all equal squared parameter entries, when that exact deletion is used. Thus the local residual J_p^o and its distinct-parameter version have the same invariance, not just the full U_p.

For a vector on the local unit residue group let P_p^+f(b)=(f(b)+f(-b))/2. Every such actual local matrix M satisfies M=P_p^+ M P_p^+ exactly. In the unitary multiplicative Fourier basis this says all entries in rows or columns indexed by odd characters chi(-1)=-1 vanish identically. Tensor by CRT: P_ell^+=P_p^+ tensor P_q^+, projecting onto the subspace even at both slot primes. On the actual b interval sum V_b by residues first, v(r)=sum_{b=r mod ell} V_b(k,y). The original full slot quadratic form, including the same shared/distinct restrictions just justified, is exactly (P_ell^+v)^* M (P_ell^+v), with conjugation convention adjusted if necessary. The projection replaces each residue class vector by the average over its four sign-related CRT residues. This is an exact grouping of actual coefficients, including their original phases; no claim the original coefficients themselves are invariant. If the component includes b=b', subtract its actual diagonal separately as in R187/R189; an arbitrary actual b-pair mask need not preserve the projection.

For precision, the full U_p transformed character vector of R189 can be expressed on each of the two quadratic classes of z. Choose for each even chi one root lambda_chi of lambda^(-2)=chi, and write nu for the quadratic character. Exactly
 v_chi(z)=lambda_chi(beta*z)*sqrt(p-1) [fhat(lambda_chi)+nu(beta*z)*fhat(lambda_chi*nu)].
Here fhat is R188's actual Gauss-sum coefficient. For odd chi the vector is identically zero. Thus on each fixed quadratic class, the full transformed matrix is a fixed rank-one matrix conjugated by a diagonal unitary whose entries are lambda_chi(beta*z). The original residual is obtained by the exact subtractions, not declared rank one itself. In particular an entry with character indices chi,chi' has its physical Mellin frequencies contained in the two roots of the corresponding squared ratio (up to conjugating indices according to the Fourier convention); the constant-in-z subtractions add only the principal mode. In the J_p^o residual the principal mode is removed exactly. This is a signed selection rule, consistent with R187's fixed-mode operators, not a new estimate of their sum.

## A02 Limitation and exact remaining joint average

The dimension of the exact surviving even-even subspace is (p-1)(q-1)/4. This is a fixed factor, not a power saving. In fact the pointwise operator norm obstruction R185 persists unchanged under the exact projection: if M=PMP, its nonzero singular values are precisely those of its restriction to ran(P), since it annihilates the orthogonal complement and maps into ran(P). On a positive proportion of complete physical unit residues, the both-distinct double residual has norm comparable to ell as R185; subtracting the principal matrices of R188 changes the local matrices by norm O(p^-2), O(q^-2) and does not change this order. Hence even exact sign symmetry and exact Mellin selection rules cannot supply the required dense bound by themselves. The original arithmetic task is the signed physical sum of the quadratic form on P_ell^+v with the actual b-only factors and phases. The existing R189 degree-selection estimate applies on this smaller basis with the same power budget, not an extra multiplicative saving. This round makes no new full dense F041 payment; other original scales, nonprimitive strata and W4/G3/A10/A14/A19/A21 remain open.

## B01 Remove the (x,h)=1 restriction from R189's actual fixed-harmonic estimate

Keep R189 B01–B03 actual Full87 primitive shell d~Q, N=2^D0>4, k0=32768, fixed rank r=27409..32768, squarefree actual cluster conductors, literal bounded w(d)=d*lambda_d, actual rough grouped short support x odd in [c A,C A] containing an odd prime, long coefficient b_y on an integer interval of O(B) points, AB<=C N, actual E_a,E_b<=C A,C B. The R189 centered additive surrogate differs from the full primitive discrepancy by O_r(N^(1-t1)), already paid once using R183's uniform absolute kernel error on xy!=N. Retain that same exact surrogate and every actual harmonic. Write
 S_d(h)=sum_{x,(x,d)=1} a_x e(-h*N*inv(x)/d)
for h nonzero, using h unit mod d on the true harmonic sum. The previous R189 estimate restricted x to (x,h)=1. For arbitrary x split the exact sum according to t=gcd(x,|h|). On a group t|h, write x=t u, h=t v, so gcd(u,v)=1 and u odd. On the true d-unit support, gcd(t,d)=gcd(u,d)=1. Therefore
 e(-h*N*inv(x)/d)=e(-v*N*inv(u)/d)
exactly, because t is a unit modulo d. The actual group coefficient a_{tu} is independent of d, supported in [c A/t,C A/t] with (u,v)=1; its energy E_t(h)=sum_{x:gcd(x,h)=t}|a_x|^2. The additional d-unit condition (t,d)=1 is independent of u within this group. To estimate the nonnegative group square, enlarge the actual d subset with this condition to all integers d~Q with (t,d)=1, or all d after dropping the t condition and keeping the exact u-unit phase. The R189 B02 bound then applies with A replaced by A/t, h by v=h/t. When the scale A/t is bounded use max(1,A/t), which is comparable to A/t since any nonempty group has t<=C A. N and the actual reciprocal phase remain unchanged. The condition (u,v*N)=1 is verified because N is a power of two and u odd. This gives
 sum_{actual d~Q,(h,d)=1} |S_{d,t}(h)|^2
 <= N^eps E_t(h) [Q+A^2/t^2+A*|h|*N/(t^2 Q)].
All positive enlargements are on squares, not on the original signed sum.

By Cauchy over the at most tau(|h|) groups, and sum_t E_t(h)=E_a, obtain the uniform result
 sum_{actual d~Q,(h,d)=1} |S_d(h)|^2
 <= N^eps E_a [Q+A^2+A*|h|*N/Q]
for EVERY nonzero original h with |h|<=C Q (adjust selectable eps for the elementary divisor bound). More precisely the bracket may remain inside sum_t E_t(h) with its t^-2 improvements and the outer tau(|h|) factor. This removes the unproved short-harmonic coprimality selection of R189 without changing the diagonal-order gate. It holds for negative h by using gcd(x,|h|). For 0<|h|<=H<=Q/4, R189 B03's actual long polynomial spacing and Cauchy apply verbatim to the FULL S_d(h); thus the R189 paid selected small-harmonic estimate
 N^eps sqrt(E_a E_b) [H sqrt(B/Q)+sqrt(H Q)]
under A^2<=C Q and A H N<=C Q^2 now covers all actual short indices, not just (x,h)=1. The complementary large harmonics remain in the exact centered expression.

## B02 Pay the large short-harmonic common-factor sector over ALL actual harmonics

This is a different complementary selection in the SAME centered additive surrogate, not another factor to multiply by the R189 fixed-h estimate. Work with all actual signed representatives 0<|h|<=d/2, (h,d)=1, d~Q. Select t=gcd(x,|h|)>=T, for any T>=1. Write S_d^T(h) for the exact restricted short sum and S_{d,t}(h) for the groups above. For a fixed h and t|h the number of short x divisible by t in [c A,C A] is <=C A/t for a nonempty group (since t<=C A). By elementary Cauchy on the actual coefficient sum,
 |S_{d,t}(h)|^2 <= C (A/t) E_t(h) <= C (A/t) E_t^div,
 E_t^div=sum_{x:t|x}|a_x|^2.
No cancellation in the inverse phase is asserted here. Cauchy across t costs at most tau(|h|)=N^o(1) on polynomial scales. Each actual t<=C A divides at most C Q/t nonzero signed h with |h|<=Q; the bound also holds for any subset of the actual allowed d-dependent harmonics. There are O(Q) possible actual d. Thus summing on the genuine d,h carrier,
 sum_{d~Q} sum_{h unit,0<|h|<=d/2}|S_d^T(h)|^2
 <= N^eps Q^2 A sum_{T<=t<=C A} E_t^div/t^2
 <= N^eps Q^2 A E_a/T^2.
The final inequality follows by interchanging the finite t,x sums and counting the at most tau(x)=N^o(1) divisors of each x. This is a bound on the same selected short coefficients in the original harmonic decomposition, including all high h and both signs. No independence of the short factors and h is required.

For the long polynomial B(omega)=sum_y b_y e(omega*y), all actual h/d are distinct reduced fractions modulo one (choose a half-open signed representative interval if a boundary is possible) separated by >=1/(4Q^2). The elementary Gram and Schur bound used in R189 now gives on the whole shell
 sum_{d,h}|B(h/d)|^2 <= C [B+Q^2 log(2Q)] E_b,
since each sorted off-diagonal geometric sum is bounded by its inverse circular distance and the row harmonic series. This is the same set of harmonics, not independent savings. Insert literal bounded w(d)/d and apply Cauchy on this exact d,h set:
 |E_large_common| <= N^eps sqrt(E_a E_b) * sqrt(A)/T * sqrt(B+Q^2).
Using E_a E_b<=C N and AB<=C N, it is at most
 N^eps [N/T + Q sqrt(N A)/T].
At A<=C N^.22, Q<=N^.5978, choose T=N^.21. The two exponents are <=.79 and .9978; strict reserve .0022, hence all-log payment uniformly on the verified actual prefix rectangles. If T exceeds the actual x support the selection is empty. More generally for Q<=N^zeta, A<=C N^alpha, T=N^tau a sufficient strict gate is tau>max(0,zeta+alpha/2-1/2). This is a real high-harmonic region, not requiring A |h| N <= Q^2. The threshold is a freely chosen internal design parameter. Apply B02 on the complement of B01's small-h selection if using both, so that the payments are disjoint; do not add two overlapping upper envelopes. All actual (x,d)=1, (h,d)=1 remain in the surrogate. The original unit replacement error is paid only once. R176 bounded-variation transfer of uniform prefix estimates remains valid; no claim about other unverified coefficient groups.

## B03 Remaining dense high-harmonic obligation

Even with all small h paid on the diagonal gate and large gcd(x,h) paid by B02, the small-common-factor high-harmonic region includes the typical gcd(x,h)=1 terms. For |h|~Q the R189 phase variation term A |h| N/Q is of order A N; the new gcd transfer does not help when t=1. The global reduced-fraction large sieve and trivial/complete short moments still encounter the Q sqrt(N) scale or worse on the highest shells. This is an insufficient upper bound, not a lower bound or counterexample to F043. A real signed average over high h,d with the actual long polynomial or an alternative arithmetic estimate is still needed. The new gates do not cover all actual parent boxes. No new complete high rank is paid; other mixed/smooth-radical and nonclustered consumers remain open.

## Status

A01-A02 give exact even-even sign-orbit reduction and physical Mellin selection rules of the true slot matrices, with a rigorous limitation: the dense pointwise obstruction survives this projection. B01 removes the short-harmonic coprimality restriction from R189 via exact gcd reduction. B02 pays the entire specified large-common-factor sector including high harmonics using the actual primitive reduced-fraction carrier. Dense small-common-factor high harmonics remain open. Neither F041 W4/G3/A10/A14/A19/A21 nor F043 high-rank/nonclustered/P01/P13/P57/P62 is closed. Complete paid Full87 ranks remain 27408/32768. No new external theorem/axiom, Lean edits, compilation, independent kernel replay or formula acceptance. construction_ready=false.
