# R199 — retained W2 quotient gate and smooth localized coprime harmonic return

Baseline 600564ef35f8bc1e1d5292a0cedc05a7af8c1334 (R198); branch compare identical. DESIGN ONLY. Frozen 1106, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs unchanged. No new external theorem or axiom, Lean edit or acceptance.

## A01 Exact quotient representation of the original double-switch carrier

Retain R192-R198 actual W2 at fixed d, xi, original class and endpoints. Use q=q_f=(n1-n2)/(d*f) integral in [q0,q1], q0~Q, nonzero signed f~F, n_i~U,r_i~R,s_i~S, n1!=n2, z=r1*s1, c=n1*r2*s2, G=gcd(abs(mathfrak a*f),c), m=c/G>1, C=URS. The true centered inverse t is a nonzero unit mod m with 0<|t|<=C_const C/G. Retain all true coefficients, original unit restrictions and full fixed signed h interval, with outside weight <=C_const/(Q R^2 S^2), H<=x^eps H0, H0=Q R^2 S^2/V, x=UV. Original H<=S on the indicated medium geometry. R198 proves n1|P=G*d*q*z*t+mathfrak a, without any gcd(n1,G) premise, and c|P'=G*n2*z*t-mathfrak a*f. The two exact zero cases were already paid separately; here take P,P' nonzero.

Define the actual integers k=P/n1 and l=P'/c. Then
 G*d*q*z*t+mathfrak a=n1*k,
 G*z*t-f*k=(r2*s2)*l,
 n2*k-mathfrak a=d*q*(r2*s2)*l.
The second follows from P'=G*n1*z*t-f*P; the third is obtained by multiplying the second by d*q and using the first and n2=n1-d*f*q. Both k and l are nonzero on the selected carrier. This is an exact reformulation of the true integer constraints, with no new free quotient or omitted coefficient. Conversely no claim every solution of the displayed relations satisfies all original constraints.

## A02 Pay the whole small-first-quotient region without a sparse coefficient premise

Choose K>=1 (internal proof threshold, independent of physical h). Select ALL actual tuples with 0<|k|<=K on the doubly nonzero sector. For fixed q,f,G, put w=z*t, a nonzero signed integer. The quotient condition gives
 |G*d*q*w+mathfrak a|<=C_const U K.
Thus w lies in an interval of length O(U K/(G*d*Q)), independent of n1,n2,r2,s2. There are O(1+U K/(G*d*Q)) integer values. Each nonzero w has at most x^eps possible signed (z,t) by divisor counting, and for each (q,f,G,z,t) the doubly nonzero R198 argument bounds the remaining true tuples by x^eps. This counts original ordered r1,s1 and r2,s2 factorizations as well. No sparse support of the actual grouped coefficient is needed; sparsity follows from this selected quotient constraint on the true carrier.

On each tuple the entire original signed h sum is <=C H. Sum over G|abs(mathfrak a*f) at cost x^eps, O(Q) q and O(F) f, and insert the literal original outside envelope. The result is
 |W2_{0<|k|<=K,P'!=0}| <= x^eps F H/(R^2 S^2) * (1+U K/(d Q)).
Relative to the original W2 scale U^2/(dQ), using the true F<=C_const U/(dQ), this is
 <= x^eps [H/(U R^2 S^2)+H K/(d Q R^2 S^2)]
 <= x^eps [Q/(UV)+K/(d V)].
The last step uses the actual H0 with its selectable x^eps loss. Since Q<U and V>=x^(1/2+4sigma) in the frozen medium geometry, the first term is power-small with large reserve. Let delta=sigma+5kappa and choose K<=d V*x^(-delta), with rounding and constants harmless; this is a sufficient payment-quality bound. One may take a slightly smaller K for additional reserve. Restore the original Wbare log factor and x^(5kappa+o(1)) phase cost ONCE, plus the source selectable/normalization allowance x^(sigma/10), to give the original E2-final saving on this region. The cases P=0 and P'=0 are kept as R198's already paid degeneracies, not counted twice. The estimate also holds on any subset of the selected tuples independent of individual h, including the complement of earlier direct W2 masks.

This is a genuinely different payment from R198's assumed section cardinality L<=RS*x^-delta, since the full original coefficient is retained and the w interval is counted. It is NOT a proof that every actual tuple has small k: t can be as large as C/G and the resulting upper envelope on |k| includes O(d Q R^2 S^2+|mathfrak a|/U), which need not be <=d V*x^-delta. Even the central geometric scale t~C/(G H) allows k of order d V at H~H0. No cancellation of the large-k region follows from the quotient identities. The actual nonzero separation also still rules out a fixed-power small-f shortcut. No complete F041 dense W2, W4/G3/A10/A14/A19/A21 or same-spectrum binding.

## B01 Use a positive smooth majorant for the actual long Cauchy square

Retain R189-R198 true centered additive surrogate on actual Full87 fixed-rank squarefree d~Q, N=2^D0>4, k0=32768,r=27409..32768, literal bounded w(d)=d*lambda_d, actual cluster P_N with bounded reciprocal prime mass and t1>.5977/32768, c N^.49<=Q<=N^.5978. The uniform primitive-to-centered conversion on the true nonzero shifted-product carrier is paid once. Use a verified R176 rough grouped prefix, actual d-independent short a_x supported on positive odd x>1 with x<=C A (contains an odd prime), long b_y on its true integer interval I contained in [1,C B], AB<=C N, E_a<=C A,E_b<=C B,C A<Q. In particular xy!=N for all INTEGER y, even if the enlarged smooth interval includes zero or negative y. The original exact centered kernel and harmonic coefficient are
 T_d^c(x,y)=1_{(x,d)=1} prod_{p|d}(1_{xy=N mod p}-1/p),
 S_d(h)=sum_{x:(x,d)=1} a_x e(-h*N*inv(x)/d),
 v_(d,h)=w(d) S_d(h)/d, h primitive mod d.
Write D(y)=sum_{d,h} v_(d,h)e(h*y/d). The exact original centered discrepancy is sum_{y in I} b_y D(y). By Cauchy, |E_cent|^2<=E_b sum_{y in I}|D(y)|^2.

Instead of the sharp interval on the latter positive square choose a fixed real nonnegative C-infinity compactly supported function psi>=1 on [0,C], with support in a fixed bounded interval, and use W_B(y)=psi(y/B), B>=1. Such a smooth function is elementary (or reuse the frozen original smooth-majorant construction with fixed dilation and translation). It is independent of d,h and x, and the original b_y is unchanged. Then
 |E_cent|^2 <= E_b sum_{y in Z} W_B(y)|D(y)|^2
 = E_b v^*G_smooth v
with the consistent complex conjugation convention, G_smooth(t,t')=sum_y W_B(y)e((t-t')y), t=h/d.
This is a new positive majorant square, NOT equality to the old sharp square. All previous components must be rechecked in this square before reuse. B02-B04 do that for the needed physical and frequency components; no arbitrary mask transfer is presumed.

For every fixed integer M>=2, finite difference summation by parts gives
 |G_smooth(t,t')| <= C_M B(1+B||t-t'||)^(-M).
Proof: the trivial absolute bound is C B. The jth finite difference of W_B is bounded in absolute value by C_j B^-j by repeated integral of its derivative, with support on O_j(B) integers. Multiplication of the Fourier sum by (1-e(t-t'))^j corresponds to that finite difference, and |1-e(t-t')|>=c||t-t'||. Combine with the trivial bound, taking j=M. This uses only fixed-order differences, not a new analytic input.

All true reduced h/d are distinct on the circle with spacing >=1/(4Q^2). For any fixed eta>0 define rho=N^eta/B. If rho>1/2 the far sector is empty. Otherwise on each row the absolute sum for ||t-t'||>=rho is bounded by
 C_M [B(1+B rho)^(-M)+Q^2(1+B rho)^(-(M-1))]
 <= C_M (B+Q^2) N^(-eta*(M-1)).
Indeed sort distances on both sides of t; the spacing bound gives at most a constant number of points per interval of width 1/(4Q^2), and the sum is dominated by the first value plus 4Q^2 times the integral of the decreasing envelope from rho to infinity. This also holds after arbitrary symmetric frequency pair deletions. Complete short additive orthogonality and C A<Q as in R197 give ||v||_2^2<=C E_a. Thus by Schur the entire far-frequency part of this actual smooth dual square is <=C_M E_a E_b (B+Q^2) N^(-eta*(M-1)). For any desired fixed power loss choose M large (depending on eta and requested power); this pays ALL far pairs, with no numerator or determinant sparsity premise and no cancellation assumption on S_d. No claim of a similarly rapid decay for the old sharp interval Gram.

## B02 Physical conductor and cross-unit payments in the SAME smooth square

The proof of R182/R198's whole noncoprime conductor payment works for W_B: it is nonnegative, bounded, supported on O(B) integers y with |y|<=C' B. For all actual x odd >1 and these y the integer xy-N is nonzero, polynomially bounded, so the fixed number of cluster prime hits and bounded reciprocal mass give sum_p |g_p(x,y)|<=C_r, g_p=1_hit-1/p. For every p, sum_{d:p|d}|w(d) T_d^c(x,y)|<=C_r |g_p(x,y)| and sum_d |w(d)T_d^c(x,y)|<=C_r by positive symmetric expansion, with actual x unit masks retained. For fixed y, sum_{x<=C A}|g_p(x,y)|<=C(A/p+1) including y=0 or p|y. Exactly the R198 Schur argument with W_B yields
 |E_b * (noncoprime conductor component of smooth square)| <= C_r E_a E_b B(1+A N^-t1).
Thus the entire same/shared-prime conductor component is paid when A>=N^gamma for fixed gamma>0, as on the original verified rough short parent scales. This is an exact conductor-pair mask, compatible with the harmonic representation.

On the remaining coprime conductors d,d', also remove the physical cross-nonunit sector (x',d)>1 or (x,d')>1 in the expanded square. This is an additive physical x,x' mask, not simply a new harmonic-pair mask. For the first condition use the positive union over p|x',p|d and the preceding |g_p| bounds on the d row, whole-conductor bound on the d' row. At fixed y and fixed x, sum over x' of the absolute majorant <=C_r sum_p |g_p(x,y)| * (A/p) <=C_r A N^-t1 (count nonzero positive multiples with no +1 term). For fixed x', sum over x <=C_r sum_{p|x',p in P_N}(A/p+1) <=C_r (1+A N^-t1), since x' is positive of polynomial size and the cluster primes are >=N^t1. This is a valid rectangular Schur bound, and the other condition follows by transposition. For their union take the positive sum of the two majorants (or partition the exact terms first). Integrate against W_B and multiply E_b:
 |E_b * (cross-nonunit sector of smooth square)| <= C_r E_a E_b B(1+A N^-t1).
Hence this entire cross-unit obstruction is paid in the exact smooth square. The same argument with the pointwise whole-conductor bound gives close-short-index mask |x-x'|<=L an upper bound C_r E_a E_b B(1+L), if used on the remaining cross-unit coprime sector. These physical masks are independent of h,h' but do depend on x,x'; they are not identified with arbitrary masks of the already aggregated vector v.

## B03 Far localization after actual physical cross-unit masks

To use B01 after B02, expand the remaining short coefficients in x,x' before applying the harmonic Gram. For each short x define the actual harmonic vector u_x(d,h)=w(d)/d * 1_{(x,d)=1} e(-h*N*inv(x)/d). Complete mode count and actual shell reciprocal mass give ||u_x||_2^2<=C, uniformly x. At each pair x,x' use the far part of G_smooth further masked by the remaining physical condition in B02 (coprime d,d', x,x' units mod both, and optional far-short-index condition). This is a possibly rectangular/non-Hermitian pairwise matrix, but both its row and column absolute sums are bounded by the same spacing envelope of B01. Finite Schur gives the bilinear far bound between u_x and u_x'. Sum |a_x a_x'|<=C A E_a by Cauchy. Thus the total absolute far contribution after these physical masks is <=C_M E_a E_b A (B+Q^2) N^(-eta*(M-1)). All additional factors are polynomially bounded; choose the fixed derivative order M large enough. This explicitly justifies using far localization on the actual remaining cross-unit carrier without falsely transferring an arbitrary x mask to the aggregated vector. Other earlier harmonic masks can be re-used only when their proof survives this expansion, or before x-dependent masks in a separately verified partition. No multiplicative combination of bounds.

## B04 Exact localized CRT inverse phase and the remaining dense arithmetic target

After B02-B03 one may keep only coprime d,d', with x,x' units modulo both, and near frequency pairs ||h/d-h'/d'||<rho. Put M0=d*d' and use the nonzero centered determinant j=h*d'-h'*d mod M0. Then (j,M0)=1 and |j|<M0*N^eta/B. In particular on the nominal B~N^.78,Q~N^.5978 this restricts the whole surviving frequency difference to |j|<=C N^(.4156+eta). For each actual coprime d,d' and each such j the actual h,h' are uniquely fixed by
 h=j*inv(d') mod d, h'=-j*inv(d) mod d'.
The product of the original inverse phases is exactly
 e(-N*j*R/M0),
where R mod M0 is the unique CRT residue satisfying R=inv(x) mod d and R=inv(x') mod d'. Indeed the two CRT factors of this phase are precisely the two original h phases after conjugation. The smooth geometric factor is W_hat_B(j/M0)=sum_y W_B(y)e(j*y/M0) in the same sign convention. An additional exact reciprocity identity is
 e(-N*j*R/M0)
 = e(N*j*inv(M0)/x - N*j/(x*M0))
   * e(N*j*(x'-x)*inv(d*x*x')/d').
To see it, subtract inv(x) from R in the CRT residues: at d the difference vanishes, at d' it is inv(x')-inv(x)=(x-x')*inv(x*x') mod d'. This gives the last factor after the sign of the original exponential is applied and multiplication by inv(d) modulo d'. For the first factor apply ordinary inverse reciprocity to inv(x) modulo M0. All inverses exist on the retained cross-unit carrier. This identity exposes the actual short difference and reciprocal real phase in the localized dense sum; it does not make its coefficient independent of the conductors.

Thus a sufficient remaining signed estimate on this single smooth square, with previously paid components removed, is an all-log power of log saving relative to N^2 for
 E_b sum_{coprime d,d'~Q} [w(d)*conj(w(d'))/(dd')]
  sum_{x,x' units mod dd'} a_x*conj(a_x')
  sum_{0<|j|<dd'*N^eta/B,(j,dd')=1}
    W_hat_B(j/(dd')) e(-N*j*R/(dd')).
Any separately paid exact physical close-short mask may be excluded in the displayed sum as in B02-B03. No new conjecture is declared an external theorem. Even without that optional mask, the ordinary absolute determinant row estimate gives B * O(Q^2 N^eta/B) up to constants, i.e. Q^2 N^eta, and thus cannot produce the required dense N^2 saving on E_a E_b~N,Q~N^.5978. In fact the rapid smooth decay removes the eta loss in a full absolute bound but not the Q^2 barrier. The remaining near-j signed joint estimate is unproved; the CRT representation and reciprocity are exact reductions only. No claim that smooth localization by itself solves the dense correlation or that earlier sparse determinant payments cover this near region. All local estimates are on the verified original rough grouped prefixes; the final Abel transfer requires the full square bound. Other smooth-radical/mixed/nonclustered consumers remain separate.

## Status

A01-A02: exact original double-quotient identities and a direct full-h small-first-quotient payment with no assumed sparse coefficient support. Large quotient dense W2 remains open. B01-B03: replace the positive long Cauchy square by a fixed smooth majorant, pay every far frequency pair to arbitrary polynomial precision, verify whole noncoprime and cross-nonunit physical payments in that square, and justify far localization after the actual x-dependent masks. B04: explicit remaining near-determinant CRT and reciprocal phase; no signed dense estimate proved. Neither full F041 W4/G3/A10/A14/A19/A21 nor F043 high-rank/nonclustered/P01/P13/P57/P62 closure. Complete paid Full87 ranks remain 27408/32768. No new external theorem or axiom, Lean edits, compilation, independent kernel replay or formula acceptance. construction_ready=false.
