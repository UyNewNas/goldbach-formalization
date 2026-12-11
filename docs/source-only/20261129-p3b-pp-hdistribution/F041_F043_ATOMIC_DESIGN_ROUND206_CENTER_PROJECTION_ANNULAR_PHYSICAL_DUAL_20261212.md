# R206 — exact resonance-center projection and physical dual of the density-free annuli

Baseline 405be02f53adcdb3ee7e45a9708bbfe767391533 (R205); branch comparison identical. DESIGN ONLY. Re-read the frozen analytic appendix (a988cba584d803ae2856a0de50efb582f4f3dd6a), ana:bare-domain, ana:bare-definition, ana:f-phase, ana:phase-variation, ana:dispersion-lengths. Preserve frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs. No new external theorem, axiom, Lean edit or acceptance. This is a dense-target calibration and exact transform, not a further claimed strict saving of either dense component.

## A01 Fold the actual resonance centers before taking absolute values

Use precisely R204-R205 original grouped Wbare. Z=RS, z=r1*s1,v=r2*s2, b=n2*z,c=n1*v, actual grouped arrays A_z,B_v (including the exact product cutoffs and original bounded coefficients), original alpha, nonzero signed f, true q interval I_f with separation endpoint retained, n1-n2=d*f*q, d=x^o(1), x=UV. Keep all actual q-independent masks in R204 and m=c/gcd(abs(mathfrak a*f),c)>1. The m=1 sector was separately paid. Original h is the fixed signed interval, H<=S on the indicated geometry. R205 expanded both q-dependent coprimalities using e|v, b0|abs(mathfrak a), l=lcm(e,b0), and paid the l>T tail, T=x^delta, delta=sigma+5kappa. On its stated Q gate it paid the endpoint smoothing error and the far resonance-filter error. Here use the exact full-circle smoothed filter (or use the unsmoothed interval on other boxes); no further smoothing assumption is needed for this folding identity.

For each fixed f,e,b0 with l<=T set M=d*abs(f)*l>0, epsilon_f=sign(f). Write the actual filter
 D_{f,l}(theta)=sum_{q in I_f,l|q} w_f(q)/q * e(-d*f*q*theta)
              = Dtilde_{f,l}(M*theta),
 Dtilde_{f,l}(tau)=sum_{n:l*n in I_f} w_f(l*n)/(l*n) * e(-epsilon_f*n*tau).
Here 0<=w_f<=1 is the actual endpoint cutoff (or 1 in the unsmoothed version). The actual C_{f,e}(theta) from R204 has coefficients at integer frequencies n1-n2, with all the original arithmetic weights independent of theta. Divide the circle into M translates theta=(a+tau)/M, a=0,..,M-1, 0<=tau<1. EXACTLY
 int D_{f,l}(theta) C_{f,e}(theta) dtheta
 = int Dtilde_{f,l}(tau) Ctilde_{f,e,l}(tau) d tau,
 Ctilde_{f,e,l}(tau)= (1/M) sum_{a=0}^{M-1} C_{f,e}((a+tau)/M).
The finite center average kills all integer frequency differences not divisible by M, by elementary orthogonality. Therefore Ctilde is the SAME weighted inverse carrier with the exact extra condition M|(n1-n2) and exponential e(tau*(n1-n2)/M). This is a signed average, not the average of absolute values. The R205 rational comb is the inverse image of one neighborhood of zero in tau, so its restricted signed integral has this same identity with the corresponding tau neighborhood. It is important to take the center average BEFORE estimating Ctilde, not to replace it by M separate uniform bounds on C. Merely knowing the comb measure does not bound C or show phase cancellation at its centers.

The finite folding identity is valid even when M>U and no actual nonzero differences survive. In the actual f range the nonzero separation also prevents choosing f polynomially below U/(dQ) as a fictitious source saving. The exact identity retains the original class and all genuine units, and introduces no new coefficient array or independence premise.

## A02 Exact projected difference energy, no additional T or U/Q cost

For the full-circle integral one can project further onto the actual frequency indices of Dtilde. Define the original q-slice
 P_{f,e}(q)=sum_{n1,z,v} alpha_n1 conj(alpha_(n1-d*f*q)) A_z conj(B_v)
             * 1_{e|v} 1_{all actual q-independent masks with n2=n1-d*f*q}
             * K_h(mathfrak a*f*inv(n2*z)/(n1*v)).
The actual n1,n2,z,v intervals and cutoffs are enforced, as are the original cross-coprime class and m>1. Thus the exact full integral is
 sum_{q in I_f,l|q} w_f(q)/q * P_{f,e}(q).
No claim this frequency projection is valid on a restricted tau neighborhood by itself: truncating tau loses exact orthogonality. For this energy formulation use the full-circle integral, for which the projected identity is exact. The already established R205 far-theta estimate is an alternative partition, not an independent saving to multiply.

The exact filter energy is
 ||Dtilde||_2^2=sum_{q in I_f,l|q} (w_f(q)/q)^2 <= C/(l Q)
by actual positive multiples and q~Q. Parseval on the projected Ctilde gives exactly sum_{q in I_f,l|q}|P_{f,e}(q)|^2. Consequently the true integral obeys
 |int D C| <= C (l Q)^(-1/2) [sum_{q in I_f,l|q}|P_{f,e}(q)|^2]^(1/2).
This is the exact original weighted q-slice energy, not an assertion that a generic theta supremum estimate implies a saving.

By R204's grouped inverse geometric argument, after summing the full signed h interval and bounding the absolute z coefficients at fixed n1,n2,v,f, the z sum is <=x^eps Z. Counting n1 by U and the genuine positive v multiples by O(Z/e) gives |P_{f,e}(q)|<=x^eps U Z^2/e. Therefore the elementary projected energy is <=x^eps (Q/l) U^2 Z^4/e^2. This returns the unsaved Wbare scale, but has no additional U/Q loss from dropping the original difference and no factor T from summing small divisor classes. The following is a sufficient precise remaining dense energy target:
 sum_{q in I_f,l|q}|P_{f,e}(q)|^2
 <= C_eps x^eps (Q/l) U^2 Z^4/e^2 * x^(-2delta)
uniformly in the actual f,e,b0 with l<=T, original coefficients, cross class and endpoints. One can instead prove a weighted average of these square roots, which is weaker. If the displayed target holds, Cauchy gives each integral <=x^eps U Z^2 x^-delta/(e*l). Divide by Z^2, sum f over O(U/(dQ)), and sum e,b0 with l=lcm(e,b0)>=e: sum_e 1/(e*l)<=sum_e 1/e^2 is bounded for every b0, and the number of b0 divisors of the fixed nonzero mathfrak a is x^eps. Thus the desired original Wbare bound x^eps U^2/(dQ)*x^-delta follows with the original phase cost x^(5kappa+o(1)) ONCE and normalization allowance x^(sigma/10). The exact normalization is checked; the strict energy estimate itself is NOT proved. This formulation is an alternative stronger second-moment target to the signed original mean, not a new external hypothesis or an independently paid F041 ancestor. It is different from the frozen W3, which squares an inner s1 sum and enlarges the outer support. No general cancellation is obtained from Fourier orthogonality alone; the projected sum is the original q relation in another representation.

## B01 Exact physical-space dual of the actual density-free annular kernel

Retain the verified R199-R205 Full87 centered smooth square, N=2^D0>4, k0=32768,r0=27409..32768, actual squarefree cluster d~Q with c N^.49<=Q<=N^.5978, literal bounded w(d)=d*lambda_d, fixed cluster reciprocal mass. Actual short coefficients a_x on positive odd x>1, x<=C A,C A<Q,A<=C N^.22; actual long b_y on O(B) integers; A,B>=1,AB<=C N,E_a<=C A,E_b<=C B. Centered conversion counted once. Let W_B be the original positive smooth majorant. In this alternative decomposition first pay the whole noncoprime conductor component and extreme central coprime band as in R205. Do NOT remove x-dependent masks before the following identities; keep all own-conductor units. The R205 retained annuli have real even smooth multipliers U_W with U_W(0)=0, scale W>=rho0=N^(-.20)/B, O(log N) total pieces. Let F_W(theta)=U_W(theta)*W_hat_B(theta), where W_hat_B(theta)=sum_y W_B(y)e(theta*y). Write its ordinary Fourier coefficients
 f_W(r)=int_0^1 F_W(theta)e(-r*theta) dtheta, r in Z.
Smooth periodicity and fixed-order integration by parts give absolute convergence of the Fourier series (or use finite Fejer approximation and the absolute coefficient bounds to pass to the exact identity). R205's derivative integral bounds imply
 |f_W(r)|<=C_(J,L) B W (1+BW)^(-L) (1+W*abs(r))^(-J).
In particular sum_r f_W(r)=F_W(0)=0 EXACTLY. With the same choice of signs as the original determinant expansion, define
 D_d(r)=w(d) sum_{x:(x,d)=1} a_x prod_{p|d}(1_{p|x*r-N}-1/p),
 C(r)=sum_{d,d' coprime} D_d(r)*conj(D_d'(r)).
This is the actual ordered coprime-conductor physical quadratic form, real since both orders occur. It is not necessarily nonnegative termwise or as a function of r. For every retained annulus the following is an exact identity:
 E_ann(W) = E_b sum_{r in Z} f_W(r) C(r).
To prove it, expand the true smooth harmonic square in x,x',d,d', with own units; its primitive determinant j is modulo M=d*d', and the phase is e(-N*j*R/M), R=inv(x) mod d and inv(x') mod d'. Substitute the absolutely convergent Fourier series of F_W. Primitive additive orthogonality gives c_M(r-NR). Divide by M. Since d,d' are coprime and each has its own unit condition,
 c_M(r-NR)/M
 = prod_{p|d}(1_{p|x*r-N}-1/p) * prod_{p|d'}(1_{p|x'*r-N}-1/p).
Indeed c_p(a)/p=1_{p|a}-1/p, and multiplying by the corresponding unit x or x' on each prime leaves its hit condition unchanged. This proves the displayed identity with all actual weights. All finite conductor sums can be interchanged with the absolutely convergent Fourier series; no new prime distribution input.

Equivalently in R205's inclusion-exclusion, K_e(r_active)/e=sum_{j in Z} f_W(r_active+j*e), by complete cyclic orthogonality on F_W. Multiplication by w(d)w(d')/M gives the exact 1/k factor, and summing the genuine mu(k1*k2) reconstructs the physical factors above. Thus the annular double-localization has a precise physical dual, including all aliases. There is no need to assume they vanish, no missing density term, and no need to replace active k weights by constants. The identity explains why repeated pure localization cannot by itself supply a signed arithmetic saving: it is an exact filtering of the same physical kernel. It does not assert that every potential signed estimate is impossible.

## B02 Strict physical far-tail payment and a concrete interval-fluctuation gate

The literal physical C(r) is bounded by C_r A E_a for all polynomially bounded integer r, including r=0 and negative r. For actual x odd >1, x*r-N is always nonzero (even for arbitrary integer r). Its polynomial size bounds the number of actual cluster prime divisors uniformly. Together with bounded reciprocal cluster prime mass, the elementary positive product argument in R182 yields sum_d |w(d) T_d^c(x,r)|<=C_r. Apply triangle over x,x' and (sum_x|a_x|)^2<=C A E_a. On arbitrary unbounded r use the crude global bound |C(r)|<=C_r Q^2 A E_a, from O(Q) actual conductors and each local factor bounded by 1 in modulus. This gives a safe summable envelope even for |r| far outside the original polynomial physical support; no bound on a nonzero integer's number of cluster factors at unbounded size is presumed.

Let R0=ceil(N^eta/W), eta>0 fixed. From the coefficient estimate in B01 the total |f_W(r)| for |r|>R0 is <=C_J B(1+BW)^(-L) N^(-eta*(J-1)). With the crude global C bound and E_b, choose J sufficiently large to pay the full physical far tail to any desired fixed power precision. This is an absolute tail in the exact annulus identity, not a new strict estimate of the retained local kernel.

For the remaining interval, since sum_r f_W(r)=0, one can subtract ANY single constant c0 from C(r) in the whole exact identity. For a useful tail bound require |c0|<=C_r A E_a. No assumption that the actual mean is small, or that a chosen density equals a local average. The complete-period mean of C(r) is exactly zero: for every coprime conductor pair the two row kernels have complete mean zero on their disjoint prime sets and CRT gives their product mean zero. However the relevant interval length 1/W can be much shorter than M~Q^2, so this does NOT establish a small local average. Taking c0=0 is always legal. A local average may also be subtracted if its actual magnitude obeys the bound; this is algebraic and does not control fluctuations.

The coefficient first difference is the Fourier coefficient of F_W(theta)*(e(-theta)-1). On its actual annular support the new factor is O(W); its fixed-order derivatives and the product rule give derivative L1 bounds C_i B W^(2-i)(1+BW)^(-L) (for i>=1, use W<=C and W^(1-i) for higher derivatives of the new factor). Hence
 |f_W(r+1)-f_W(r)|<=C_(J,L) B W^2 (1+BW)^(-L)(1+W*abs(r))^(-J),
 and sup |f_W| + sum_r |f_W(r+1)-f_W(r)| <= C_L B W(1+BW)^(-L).
The Fourier-coefficient estimate uses integer r; periodic endpoint integration is legitimate. It also applies to the final constant-scale annulus.

Define the actual interval fluctuation
 P_W(T)=sum_{-R0<=r<=T} (C(r)-c0), -R0<=T<=R0.
Discrete summation by parts on this finite interval gives
 |E_ann(W)| <= C_L E_b B W(1+BW)^(-L) max_T |P_W(T)| + paid far tail.
Therefore a sufficient dense target, with a stronger log budget to sum all annuli, is
 max_T |P_W(T)| <= C_L (A E_a/W) (log N)^(-L)
for every prescribed L on the retained annular scales, with some actual bounded c0 as above (zero is permitted). This returns <=C_L E_a E_b AB/log^L N, which is the correct N^2/log^L N square budget on the actual boxes. The target is a uniform interval-fluctuation estimate at physical length ~1/W, not a statement that the complete CRT period is already equidistributed on these intervals. A weaker sufficient target is the signed weighted sum itself. The elementary pointwise bound yields only O_r(A E_a R0) on P_W(T); it does not establish the required log gain. On nominal B=N^.78 and lowest W=N^(-.98), length 1/W~N^.98, still below Q^2~N^1.1956. The complete-period mean therefore cannot be invoked as the needed interval estimate.

This exact identity also explains how the earlier high-active-rank counting and density problem reappears in the physical formulation; one must not count the annular representation as a separate independent source of cancellation. The strict extreme-central and far-harmonic payments from R205 remain valid, and the physical far tail here is a valid alternative localization on the same annulus. All final Abel transfers and actual mixed/smooth-radical/nonclustered consumers still need the remaining signed bound. No new complete rank is paid.

## Status and stop condition

R206 gives an exact folded resonance-center projection and correct q-slice energy normalization, avoiding an artificial U/Q loss and extra T cost in the sufficient F041 dense target. It gives an exact physical dual of the density-free F043 annular kernel, a rigorous far-tail payment, and a precise interval-fluctuation target with the actual coefficients. Neither target is proved. The projection and Fourier dual are exact rearrangements, not independent new power savings for the dense remainder. Do not continue reporting more localization identities as formula closure. A successful next proof must produce a genuinely new signed energy/interval discrepancy bound on these actual carriers, or return to the original registered same-spectrum inputs (whose actual Lean bindings remain open). No new external theorem or axiom, Lean edit, compilation, independent kernel replay or formula acceptance. F041 W4/G3/A10/A14/A19/A21 and F043 high-rank/nonclustered/P01/P13/P57/P62 remain OPEN. Complete paid Full87 ranks remain 27408/32768. construction_ready=false.
