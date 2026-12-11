# R179 — balanced trilinear Kloosterman operator bound for the full W4 kernel

Baseline R178 commit afbbe88770ca8c10df85c1dd68ad4d20e3b2341e. Preserve frozen 1106 arithmetic target, literal rho, S1/S2, hTail, four NumericGates/eight ClassicalInputs. DESIGN ONLY: no new external theorem is admitted as an axiom, no Lean edit/compilation/acceptance. The published Bettin–Chandee inequality is used only as a target statement whose specialized proof must be reconstructed internally from the existing Weil/elementary amplifier toolkit.

## A01 Exact reciprocal transform of the original W4 kernel

Use the actual source W4 (analytic-appendix.tex, W4 definition and E3 reduction): for dyadic B,C,F,S,H,
 W4 = sum_{b~B,c~C,f~F} g(b,c) | sum_{s~S} lambda_s sum_{0<|h|<=H,(c,bs)=1} omega_h e( a f h * overline{bs}/c ) |^2,
where 0<=g(b,c)<=1 is the original smooth product majorant, |lambda_s|,|omega_h|<=x^epsilon, and all original gcd/prime-power cutoffs remain. Any additional (c,a)=1 restriction is a row mask in c. Split signs of f,h; theta=a*f is nonzero on each retained block.

For (bs,c)=1, the exact modular inverse reciprocity identity is
 e(theta*h*overline{bs}/c)
 = e(-theta*h*overline{c}/(bs)) * e(theta*h/(b*s*c)).
No approximation and no change to the target. Put m=c and n=bs. The two dyadic scales are exactly balanced:
 M=C, N=B*S, and the locked source has C~B*S.
For fixed s, the n-sequence is supported only on multiples of s:
 beta_n = v_{n/s} * psi((n/s)/B) * 1_{s|n},
so ||beta||_2^2 <= B ||v||_2^2, not BS ||v||_2^2. This sparse support is essential. The coprimality condition becomes (m,n)=1 exactly. The numerator variable is h~H and the fixed coefficient is theta=a*f.

The second exponential e(theta*h/(b*s*c)) is the exact smooth reciprocal remainder. On the original locked scales B=UR, C=URS, F<=U/Q, H<=Q R^2 S^2/V, UV~x:
 F*H/(B*S*C) <= 1/x,
 F*H/C^2 <= 1/x.
Consequently the phase and every fixed mixed logarithmic derivative in b,c,h are O(|a|/x) times the appropriate inverse coordinate powers. Apply the exact bounded-variation multivariate Abel representation already derived in R176; its total variation cost is O(1+|a|/x) (or x^o(1) under the registered outer coefficient gate). This does not create a grid or boundary error. Prefix restrictions preserve arbitrary coefficient sequences and the exact coprimality mask.

## A02 The only new analytic lemma required: balanced Kloosterman C1 mean square

For fixed s,f define the matrix on b~B and c~C
 T_{s,f}(c,b) = 1_{(c,bs)=1} * psi_c * psi_b *
   sum_{0<|h|<=H} omega_h e(-theta*h*overline{c}/(bs) + theta*h/(b*s*c)).
The row and column smooth weights are contractions on l2; the residual phase is handled by A01. We need the following *internal lemma*:
 ||T_{s,f}||_{op}
 <= x^epsilon * (1+|theta|H/C^2)^(1/2)
    * sqrt(H) * [ H^(7/20) C^(19/20) + H^(1/2) C^(7/8) ].
Here the operator norm is from l2(b~B) to l2(c~C), and the bound is uniform in f,s, the actual bounded omega_h, and all original row masks.

This is precisely the dual form of the balanced trilinear Kloosterman-fraction estimate with M=N=C, numerator length A=H, and arbitrary sequences alpha_m,beta_n,nu_a:
 |sum_{a~A,m~M,n~N,(m,n)=1} alpha_m beta_n nu_a e(theta*a*overline m/n)|
 <= ||alpha||_2 ||beta||_2 ||nu||_2
    (1+|theta|A/(MN))^(1/2)
    [ (AMN)^(7/20+eps)(M+N)^(1/4)
      +(AMN)^(3/8+eps)(AN+AM)^(1/8) ].
We do NOT import this as a new external axiom. Reconstruct only the needed C1 mean-square from the original Bettin–Chandee amplifier proof:
1. Define C1(M,N,A;beta,nu)=sum_{m~M}|sum_{a~A,n~N,(m,n)=1} beta_n nu_a e(theta*a*overline m/n)|^2.
2. Open the square; retain the exact determinant-zero/diagonal contribution and its full gcd/divisor multiplicity.
3. For the nonzero determinant, introduce the complementary divisor used in the original C1 proof, complete the n-variable, and apply exact reciprocity/Poisson.
4. Bound the resulting complete and incomplete Kloosterman sums by the already used ordinary Weil input; split every zero-frequency, nonzero-frequency, and shared-gcd case before applying the divisor bound.
5. Use the prime amplifier and optimize its length to recover the two terms (AMN)^(7/20)(M+N)^(1/4) and (AMN)^(3/8)(AN+AM)^(1/8). The coefficient beta_n is arbitrary, so support on n=s*b and nonsquarefree b are allowed; no squarefree or independence assumption may be introduced.
6. Apply l2 duality in alpha_m. The perturbation e(theta*a/(mn)) is the exact residual from A01 and is absorbed by the bounded-variation transfer; its scale parameter is |theta|A/(MN)<=|a|/x.

The published theorem statement is recorded only as a checkable proof target in Wright, *Trilinear Kloosterman fractions I*, arXiv:2604.25177, lines 271–303; that paper also describes the original C1/complementary-divisor mechanism at lines 328–423. The R179 proof obligation is to reconstruct the specialized C1 bound from the original amplifier/Weil argument, not cite the theorem as an assumption.

## A03 Hilbert–Schmidt transfer: the b-sum stays outside the square

An important ordering point: after Cauchy in s we have a Hilbert–Schmidt norm over (b,c), not a square of a b-sum. Do NOT replace it by sum_c |sum_b ...|^2.

The operator lemma controls the matrix T_{s,f}. Its rank is at most the number of b-values, O(B), hence
 ||T_{s,f}||_HS^2 <= B ||T_{s,f}||_op^2
 <= x^epsilon * B*H*(1+|a|/x)
       * [ H^(7/10) C^(19/10) + H C^(7/4) ].
This is the correct direction: Hilbert–Schmidt <= sqrt(rank)*operator norm. No cancellation across b is assumed.

Now apply Cauchy only to the original s-sum:
 |sum_s lambda_s A_s(b,c,f)|^2
 <= (sum_s |lambda_s|^2) * sum_s |A_s(b,c,f)|^2,
with sum_s|lambda_s|^2<=x^epsilon S. Sum over the original b,c,f and then use A03 for each fixed s,f. There are O(S) choices of s and O(F) choices of f. Therefore
 W4 <= x^epsilon * B*F*S^2*(1+|a|/x)
       * [ H^(17/10) C^(19/10) + H^2 C^(7/4) ].
The additional smooth cutoffs and dyadic subdivisions cost only x^o(1) by A01. This estimate pays ALL b,c frequencies; it is not a central-band or selected-lane estimate.

## A04 Comparison with the exact original W4 target

The existing source spectral polynomial J^2 contains the positive regular term
 J^2 >= x^{-o(1)} |a|^vartheta * B^2 * F * H^2 * S^7,
because Z=S^2 and the source term is (HS)^2 F * |a|^vartheta * (C*B*Z)*Z.
Divide A03 by this term:
 W4/J^2 <= x^epsilon * |a|^{-vartheta} * (1+|a|/x)
   * [ H^(-3/10) * B^(9/10) * S^(-31/10)
       + B^(3/4) * S^(-13/4) ].
This is an exact symbolic acceptance gate. For every block, check both
 (9/10)log_x B - (31/10)log_x S < 0,
 (3/4)log_x B - (13/4)log_x S < 0,
with a fixed margin after all dyadic and outer losses. Since H>=1 and |a|>=1, these are the worst cases.

At the locked nominal exponents carried by the current scale audit,
 log_x B = 0.401955995, log_x S = 0.196084005, log_x C=0.598040000,
the two saving exponents are
 delta_1 = 3.1*0.196084005 - 0.9*0.401955995 = 0.246100020,
 delta_2 = 3.25*0.196084005 - 0.75*0.401955995 = 0.335806020.
Thus W4/J^2 <= x^(-0.246100020+o(1)) on this nominal block, before the already registered x^{O(kappa)} outer transfer. The original kappa gate is far smaller than this reserve. For other blocks use the symbolic inequalities, not the nominal decimals.

This replaces the earlier R174–R178 local-frequency partitions for the W4 consumer: all frequencies are included in the matrix operator estimate. It does not automatically pay unrelated W2/G3/A10/A14/A19/A21 consumers unless their source reduction is literally the same W4 matrix with the same scale gates.

## B01 F043 exact E3 consumer

The frozen analytic appendix's E3-bare reduction and W4 definition (analytic-appendix.tex around lines 390–510) convert the F043 current-medium branch to the same W4 form after its existing cross-coprime partition, polarization, and bounded-variation transfer. In that reduction b=n2*r1, c=n1*r2*s2, and the remaining s variable is the fixed factor in bs; the phase and gcd condition are exactly those in A01. Therefore, once the internal C1 lemma is proved and A04's blockwise scale gates are verified, the F043 current-medium E3 consumer inherits the all-frequency W4 saving. The original E3-to-E2 normalization is unchanged and receives an additional x^(-delta_1/2+o(1)) factor on the nominal block.

This is a conditional closure of the E3 medium consumer, not yet a closure of every F043 branch. In particular the independent Full87 high-rank conductor ledger from R177/R178 remains at 27408/32768; the present W4 substitution does not silently increase that count or prove the remaining nonclustered/P01/P13/P57/P62 consumers.

## Status and next proof obligations

- Exact W4 reciprocity, balanced scales M=N=C, sparse n=s*b support: established by identities and source definitions.
- Correct operator-to-Hilbert–Schmidt transfer: established, including the rank-B factor.
- Conditional W4 numerical budget: strong nominal power saving, subject to checking the actual blockwise scale gates.
- Internal C1 amplifier/Weil proof: NOT YET WRITTEN OR VERIFIED; this is the sole new analytic core lemma.
- F043 E3 medium consumer: conditionally paid once C1 is established; independent high-rank ledger remains open.
- No new external theorem/axiom, no Lean edit, no compilation, no independent kernel replay, no formula acceptance.
construction_ready=false.
