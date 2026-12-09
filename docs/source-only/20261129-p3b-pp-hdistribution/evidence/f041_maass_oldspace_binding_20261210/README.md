# F041 S03/S04 — actual Maass packet row binding through the original B15 pairing

Baseline ee12b7ce676fa72e7d829f393048459a3ff6c84e. Active S1 b=3/4; frozen 1106 and S2 unchanged. The generic switched F043 variance route remains stopped as recorded at baseline. This round returns to the independently necessary original F041 same-family applicability. Mathematical/source-level deduction from already registered classical facts, NOT Lean acceptance, construction of the actual classical eigenfamily, or a new external theorem. No change to the eight-field structure or external input registry.

## 1. Exact existing consumer and reuse boundary

Read on baseline:
- Part3ActualMaassPacketApplication.maassPacket_of_classical (its hABL still states the relative quadratic energy estimate on the actual rows);
- Part3ActualExceptionalPacketApplication.exceptionalPacket_of_local_ABL (same issue, finite weighted exceptional sum);
- Part3ActualMaassBasisBinding.actual_cuspidal_hilbertBasis_of_complete_family and Part3ActualQuotientMaassPeriod.actual_maass_basis_fourier_rows_of_quotient, used in the accepted conditional same-family root of evidence/f041_same_family_root_20261209;
- P3BM001ActualSquareE2W4B15OppositeMaassTrace.maass_packet_inner (private), Part3ActualCommonOrderProbe.common_orderProbe;
- accepted H comparison architecture, Part3ActualHolomorphicOldspacePacket.finite_cauchy_parseval_packet and Part3ActualHolomorphicPacketAssembly.oldspace_divisor_loss (both private, existing open-private pattern).

Prior S03/S04 source derivation already checked ABL K=1 and the abstract packet norm, see evidence/f041_packet_application_20261208. Do NOT recount those as new. The remaining actual M-row binding is that a finite oldspace expansion is an equality of the actual quotient L2 vectors, whereas the consumer R is defined using the actual two-cusp radial Fourier formula. We show how to derive the packet relation for that very R, not assume a free row identification. The oldspace decomposition/normalized dilations/newform and Hecke facts remain the original classical inputs.

## 2. Specialize the original cusp geometry without general cusp infrastructure

External source checked directly: Assing–Blomer–Li, Uniform Titchmarsh divisor problems, arXiv:2005.13915v1, pp.8–10, (3.3), Lemma 3.1, proof (3.6), Lemma 3.2, https://arxiv.org/pdf/2005.13915. Original manuscript analytic-appendix.tex at b09e5791235ea2249ebc100db9d728251b276efa, app:classical and ana:packet-coefficient. No use outside its registered ABL packet input. In their Lemma 3.1 take Q=z, s_cusp=1, newform level ell|z, d|z/ell and A coprime to z, n coprime to A. The extra indicator/index K is 1 since z/(d ell) divides z.

Here is a direct weight-zero matrix realization on the actual cusp-one frame, which avoids new general-cusp machinery. Write w for the upper-half-plane coordinate, sigma_1(w)=z*w/(z*w+1), W_ell(w)=-1/(ell*w), and L=z/(d ell) (positive integer). For f of level ell and f_d(w)=f(d*w), its integral translation periodicity gives
    f_d(sigma_1(w)) = f(d-d/(z*w+1))
                       = (f o W_ell)(L*w+1/(d ell))
                       = F(L*(w+1/z)).
This is a literal equality of arguments modulo the integer translation by d; all maps preserve the upper half-plane. f and F have the same Laplace eigenvalue by the original registered classical facts (Fricke/Atkin-Lehner on newforms). No new proof of that external theorem is attempted. It is the specialization of ABL's displayed (3.6) to cusp 1. The normalizing constant for a unit dilation is independent of w and frequency and appears in BOTH rows. Retain it (or include it in F) rather than assuming raw unnormalized level-ell functions are unit vectors at level z.

For nonzero signed integer m, the unit-period Fourier coefficient of F(L*(w+1/z)) at height y vanishes unless L|m. If L|m, split the real x integral into L pieces and substitute t=L*x+L/z. The geometric root-of-unity sum gives
    Fourier_m(f_d o sigma_1; y)= e(m/z) Fourier_(m/L)(F;L*y).
The same formula follows for negative m without complex conjugating the multiplier. In the actual orderRadial convention (Part3ActualCommonOrderProbe),
    orderRadial m nu y = 2 sqrt(y) K_nu(2*pi*|m|*y),
    orderRadial (m/L) nu (L*y)=sqrt(L)*orderRadial m nu y.
Hence for the actual normalized signed row of the normalized dilation,
    R_d(m)=0 if L does not divide m,
    R_d(m)=sqrt(L)*e(m/z)*R_F(m/L) otherwise,
with the frequency-independent normalization included in F. The row identity follows from Fourier equality and nonvanishing of the radial function at some height, using actualRealK_ne_zero for real order and imaginaryK_nonzero_anchor for imaginary order (already used in Part3ActualRealMaassFourierK / Part3ActualImaginaryMaassFourierK). Do not divide by K at arbitrary height in the regular case.

Because gcd(A,z)=1, L|A*n iff L|n. If L|n, gcd(A,n/L)=1. Apply the original normalized Hecke relation for F (the registered newform/Fricke/ABL data) at signed frequencies. It gives, for each dilation separately,
    R_d(s*A*n)=lambda_d(A)*e(s*(A-1)*n/z)*R_d(s*n), s=+1 or -1,
    |lambda_d(A)|<=d(A)*A^(7/64).
The vanishing branch satisfies this identity too. The same sqrt(L) appears on both sides and cancels. This derives the original relation for the *actual frame* and radial normalization, not a new abstract Fourier normalization. We need not assume a common Hecke eigenvalue for distinct d. This remains a source-level application of the existing external facts, not construction of their instances for the actual quotient.

## 3. New actual L2-to-row bridge: reuse the B15 pairing

Let v denote a single oldspace block of common eigenvalue lambda, and B its finite orthonormal basis e_i, with actual normalized dilations f_d. Let E_i, F_d be their actual quotient L2 vectors, and suppose the registered expansion E_i=sum_d xi(i,d)*F_d holds in L2. This is the correct place to use the original oldspace facts; it is NOT necessary to assume a pointwise identity between arbitrary L2 representatives.

For any finite J, complex b, s=+/-1 and A>=1, all signed frequencies s*A*n (n>0) are nonzero. Define the original dephased packet P_A(U)=sum_{n in J} b(n)e(-s*A*n/z)R_U(s*A*n). Choose a continuous compact positive-height probe psi with
    c=orderProbe 1 psi (maassOrderAt lambda) != 0.
Existence: the continuous radial function orderRadial 1 nu is nonzero at some positive height by the two nonvanishing suppliers above. Take a nonnegative continuous bump eta supported in a small compact interval where its norm is positive, with psi=eta*orderRadial 1 nu. The probe integral becomes integral eta*y^-2*|orderRadial 1 nu y|^2 dy >0. For the regular case choose the nonzero anchor, not an arbitrary fixed y. The probe is fixed within the entire eigenvalue block, independent of i,d,A,J,b. It is not an additional classical input.

Apply the already present private maass_packet_inner with one=true, index s*A*n, weights b(n)*e(-s*A*n/z), and the SAME psi for all vectors. This theorem exactly identifies the inner product with a common original Poincare packet vector B_A:
    <B_A,E_i>=c*P_A(E_i), <B_A,F_d>=c*P_A(F_d).
It uses common_orderProbe, so the scalar does not depend on n or A. Linearity in the SECOND argument of the complex inner product now gives
    c*P_A(E_i)=sum_d xi(i,d)*c*P_A(F_d),
    P_A(E_i)=sum_d xi(i,d)*P_A(F_d).
No separate Fourier row expansion assumption, continuity of an arbitrary point-evaluation functional on L2, selection of different Maass families or extra spectral premise. Likewise expand each F_d in the finite orthonormal basis of its own block:
    F_d=sum_i <E_i,F_d>*E_i,
    P_1(F_d)=sum_i <E_i,F_d>*P_1(E_i).
Parseval on the unit F_d gives |P_1(F_d)|^2<=sum_i |P_1(E_i)|^2. All of these are within the original quotient, same eigenvalue, same actual radial rows, same observing cusp and original dephase. This is the new necessary mathematical bridge. Existing same-family root already selects R once and binds quotient vectors; do not construct another independent R to apply this argument. If classical dilations are given by representatives of the same L2 vectors, the pairing removes the need for a pointwise AE-to-smooth argument.

## 4. Consume the literal packet energy, retaining classical geometry inputs

By section 2 or the already registered exact ABL low-level relation, dephasing yields
    P_A(F_d)=lambda_d(A)*P_1(F_d)
for gcd(A,z)=1 and all n in J coprime to A. Apply finite complex Cauchy exactly as in the existing H proof:
    sum_i |P_A(E_i)|^2
      <= (#d) * (sum_i sum_d |xi(i,d)|^2)
         * d(A)^2 A^(7/32) * sum_i |P_1(E_i)|^2.
With both finite cardinalities <=d(z) and original coefficient bound |xi|<=Xi0 (or Xi0*z^(delta/4), if retained as subpower), obtain the registered loss Xi0^2*d(z)^3*d(A)^2*A^(7/32) (with the indicated additional subpower in the latter case). Use the original (3.3) for a sufficiently small epsilon: theta=7/64<1/2, hence the negative exponent theta-1/2+epsilon permits an absolute Xi0, uniformly in oldspace/dilation. No new J.card or number-of-blocks multiplier.

Within a block the height cutoff and weight depend only on the common lambda. For regular blocks multiply by 1_{|t|<=V}/cosh(pi*t), and sum the nonnegative sums over the countable original family, using ENNReal if infinite. For exceptional blocks multiply by the nonnegative W^tau(lambda), W>=0 including W=0, and sum the finite original exceptional set. Crucially, the entire original same-family labels must be partitioned into these blocks: this is the classical oldspace decomposition input, not inferred from an arbitrary orthonormal basis by fiat. If a basis supplied by the same-family root differs by a unitary transformation within equal eigenvalues, the identical pairing with B_A plus Parseval on that eigenspace preserves the energy (including both sides separately), subject to the actual decomposition and completeness. No mixing different eigenvalues.

The result is precisely the hABL inequality of maassPacket_of_classical and the local hABL of exceptionalPacket_of_local_ABL with a single uniform K=Xi0^2. Then the existing divisor_pow_subpower / real-integral / regularPacket_of_maass / original F041 root machinery consumes it. The exceptional field still uses the original local finite level application; do not duplicate it. This is a conditional application route, not evidence that the classical decomposition has already been instantiated on the actual quotient. The old source-level ABL derivation is preserved; the new part is the exact pairing-based transport into the actual R used by the consumer, with the specialized frame identity as a check.

## 5. Actual finite exact test

Executed local Python (Fraction, sympy.divisors) exit 0. Output: 2531 103850. Verified the projective cusp-one Fricke matrix relation for every z<=150, ell|z, d|z/ell, and L|An iff L|n and signed rational phase cancellation for the specified coprime A,n. This is an exact algebra test, not a numerical check of Maass coefficients or Lean verification.
```python
from fractions import Fraction as F
from math import gcd
from sympy import divisors
def mm(a,b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)) for i in range(2))
cases=phases=0
for z in range(1,151):
    for ell in divisors(z):
        for d in divisors(z//ell):
            d=int(d); ell=int(ell)
            L=z//(d*ell)
            left=mm(((d,0),(0,1)),((z,0),(z,1)))
            right=mm(((1,d),(0,1)),mm(((0,-1),(ell,0)),((L,F(1,d*ell)),(0,1))))
            assert left==tuple(tuple(d*x for x in row) for row in right)
            cases+=1
            for A in [1,2,3,5,7,11]:
                if gcd(A,z)!=1:continue
                for n in [1,L,2*L,3*L+1,7]:
                    assert (A*n%L==0)==(n%L==0)
                    for s in [-1,1]:
                        assert F(-s*A*n,z)+F(s*(A-1)*n,z)==F(-s*n,z)
                        phases+=1
print(cases,phases)
```
The divisibility test needs only gcd(A,z)=1; the actual Hecke step additionally requires gcd(A,n)=1, which is unchanged in the consumer.

## 6. Minimal implementation and terminal delta

When compiler available, smallest worthwhile target: one actual oldspace packet application using maass_packet_inner (open private), nonzero common probe, finite inner-product/Parseval comparison; feed the exact existing hABL consumers rather than introduce another general spectral API. Reuse already registered ABL low-level coefficient relation where available, so the specialized Fricke proof need not become a redundant production module. Real source binding still requires the original classical normalized oldspace decomposition on the SAME quotient family (including regular and exceptional). The remaining H classical instance, actual same-family trace, other field applicability, F043 actual signed error and matching density remain OPEN. No attempt at proving external newform decomposition or Kim–Sarnak from scratch. No edits to original production modules, no G19/Full87/cache work, no fresh axiom/sorry. Slava SSE 429; P1 session terminated. Main skill read; supporting references unavailable in previous attempts. New necessary source-level mathematical row-transport deduction 1; actual instantiated classical data 0; new compiled/kernel nodes 0/0; F closure 0; S1 closure 0. Do not count prior ABL K=1 or existing abstract finite comparison again. This deduction remains uncompiled; a same-family application must actually consume it before acceptance.
