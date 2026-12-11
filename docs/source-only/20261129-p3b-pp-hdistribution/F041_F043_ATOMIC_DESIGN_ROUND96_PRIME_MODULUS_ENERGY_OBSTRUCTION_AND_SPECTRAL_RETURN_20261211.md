# Round 96 — prime-modulus energy obstruction and return to the original W4 spectral kernel

Baseline 3bcb7d9b8e6668b68365b3c33f945b80de6a98e4; R95 file re-read at blob 6669ab60d0905ed64e5467031acb7ca58e73fafb. DESIGN ONLY. Frozen 1106, original rho, S1/S2, hTail, canonical F041 eight fields and four NumericGates unchanged. New exact result: the R94/R95 nonzero joint kernel is a rank-three hyper-Kloosterman transform at prime modulus, and its two-dimensional Fourier energy is concentrated almost entirely off the zero axes. This rules out a uniform pointwise power saving as a valid closure strategy. It does NOT rule out the actual weighted aggregate. The correct remaining target is the original varying-modulus W4 reciprocal kernel and the manuscript's common-frequency spectral return. Exact W4 regrouping and some multiplicity modules already have separate audits. No new external theorem, axiom, Lean edit/compile, accepted F formula or actual row census.

## S01 exact inputs and scope

R95 baseline above, R94 blob 7078110eac171c42c2fb70f892e43ba6ceb67b5d, frozen manuscript appendix blob 7cf3bbb16cd8924565eb439e474e0674f04631da, especially ana:W3-definition, ana:W4-definition, ana:W4-expansion, ana:beta-definition, ana:multiplicity-bound, ana:kernel, ana:spectral-polynomial, ana:returned-polynomial and ana:scale-substitution. Existing actual audit docs: F041_ACTUAL_W3_COUNT_AUDIT_20261202, F041_ACTUAL_W4_EXPANSION_AUDIT_20261202, F041_ACTUAL_W4_FIBER_AUDIT_20261202, F041_ACTUAL_W4_MULTIPLICITY_AUDIT_20261202, F041_ACTUAL_FOURIER_AUDIT_20261202, and evidence/f041_E2_return_20261203/README.md. The audits are partial, not a claim the locked F041 or F043 is accepted.

R95 exact residual uses a fixed effective modulus v and a complete two-variable kernel after Fourier completion in r1 and affine q. Keep all R95 zero-axis and affine-step identities as valid local lemmas on their stated masks. Do not claim they estimate the remaining both-nonzero modes. Do not combine R95 cuts depending on the outer modulus c with the original beta regrouping unless coefficient independence of c is re-proved: a c-dependent truncation can make beta depend on the future spectral level and invalidate the common-m interval hypothesis.

## P01–P04 exact prime-modulus kernel identification and Parseval obstruction

P01 For prime p and theta,l,j nonzero mod p define
 T_p(theta;l,j)=sum_{u,n in F_p^*} e_p(theta/(un)+l u+j n).
The substitutions x=l u and y=j n are bijections on F_p^*. Hence
 T_p(theta;l,j)=sum_{x,y in F_p^*} e_p(x+y+theta*l*j/(xy)).
This is exactly the rank-three hyper-Kloosterman sum Kl_3(theta*l*j;p), in the convention Kl_3(a;p)=sum_{x y z=a, x,y,z nonzero}e_p(x+y+z). This is an exact identity, not a bound.

P02 Regard T_p as the two-dimensional additive Fourier transform of F(u,n)=1_{u,n nonzero}e_p(theta/(un)). Finite orthogonality gives
 sum_{l,j mod p}|T_p(theta;l,j)|^2
 =p^2 sum_{u,n mod p}|F(u,n)|^2
 =p^2(p-1)^2.
No Weil, Deligne, or spectral input is used.

P03 R94 Z01 axis identity specializes to T_p(theta;0,j)=C_p(theta)C_p(j), and similarly T_p(theta;l,0)=C_p(theta)C_p(l), where C_p(a)=sum_{x!=0}e_p(ax). For theta nonzero, C_p(theta)=-1; C_p(0)=p-1 and C_p(a)=-1 for a nonzero. Thus each full axis energy is
 sum_j |T_p(theta;0,j)|^2=p(p-1),
and likewise for the other axis. Their intersection contributes |T_p(theta;0,0)|^2=(p-1)^2. By inclusion-exclusion, union of both axes has energy p^2-1. Therefore the both-nonzero region has exact energy
 p^2(p-1)^2-(p^2-1).

P04 There are (p-1)^2 off-axis pairs, so their mean squared magnitude is
 p^2-(p+1)/(p-1).
Consequently at least one nonzero pair has |T_p(theta;l,j)| >= sqrt(p^2-(p+1)/(p-1)) = p(1-O(p^-2)). In particular no uniform pointwise estimate |T_p|<=p^(1-delta) for all nonzero l,j can hold for any fixed delta>0. This is not a counterexample to the actual weighted interval sum: the actual coefficients F_I(l), F_J(j), outer labels and varying moduli are highly structured. It proves that paying every nonzero mode separately by a power-saving complete-kernel bound is the wrong target. Prime moduli are squarefree, so the R94 p-adic stationary vanishing for prime powers of exponent >=2 cannot eliminate this obstruction.

## B01–B03 interval Fourier energy and why plain Cauchy does not close

B01 For an integer interval I of length L and modulus v define F_I(t)=v^-1 sum_{a in I}e_v(-ta). Let m_I(r)=#{a in I:a=r mod v}. Finite Parseval gives
 sum_{t mod v}|F_I(t)|^2 = v^-1 sum_{r mod v}m_I(r)^2
 <= (L/v) ceil(L/v).
This is exact for intervals longer than v as well; no assumption L<=v. For the R95 r1 interval use modulus v and length <=C R; for q interval use modulus v0=v/g and length <=C Q. The normalized coefficients in R95 are exactly these F_I.

B02 In the coprime affine branch g=1, R95 A03 is a bilinear pairing sum_{l,j mod v}F_I(l)F_J(j)T_v(theta;l,j), up to unit phases and exact inclusion-exclusion coefficients. Parseval for T_v gives ||T_v||_2=v*phi(v), because there are phi(v)^2 unit pairs and the original phase has modulus one. Cauchy therefore gives only
 |pairing| <= phi(v)*sqrt(RQ)*sqrt(ceil(R/v)ceil(Q/v)).
When R,Q<=v this is at most v sqrt(RQ). Relative to the trivial rectangle size RQ the ratio is v/sqrt(RQ), not a saving when v>UR*x^.001 and Q/U is within the original tiny gap: log_x(UR)=Tmod+d_gap-b_S >=153/256+sigma-0.1981565 >0.399. Thus v/sqrt(RQ) is a large positive power, not small. If either interval exceeds its modulus, the ceiling factors make the bound no better. This is a precise failure of the plain two-dimensional Parseval/Cauchy return, not a lower bound on the actual weighted sum.

B03 The exact R95 restricted nonunit kernel is a finite average of T_v with shifted second frequencies. The prime g=1 subcase already contains the obstruction, so averaging over z mod g cannot solve the general problem by itself. The remaining both-nonzero aggregate must use correlations between the actual interval Fourier coefficients, k=hs'-h's, outer arithmetic labels, and the varying moduli. Do not declare the R95 nonzero modes paid from R94 K02 local degeneracy or a pointwise hyper-Kloosterman estimate.

## C01–C04 exact return to the manuscript W4 spectral object

C01 Start from the actual W3 positive square, not the R95 completed local kernel. Its exact second-Cauchy reindexing is already audited: b=n2*r1, c=n1*r2*s2; expand the square with s1,s2,h1,h2; put z=s1*s2 and y=f*(h1*s1-h2*s2). The reciprocal phase is exactly
 e( a*y*inv(z*b)/c ),
with original reciprocal coprimality. Group all labels with the same (y,z) into beta(y,z). The W4 expansion audit verifies beta is independent of b,c and of the future Poisson frequency. The W4 fibre audit verifies the map to actual b,c fibres and a subpower fibre payment. The multiplicity audit verifies the beta L2 source bound and its subpower payment. Keep the exact diagonal y=0 separate; do not replace it by an off-diagonal estimate. This is the right object for the original spectral route because its coefficient is independent of the modulus and Poisson frequency.

C02 For fixed c and z, exact Poisson summation in the b variable gives
 sum_{(b,c)=1}psi(b/D)e(a*y*inv(z)*inv(b)/c)
 = (D/c) sum_{m in Z} widehat{psi}(mD/c) S(m*inv(z),a*y;c),
where S(A,B;c)=sum_{x mod c,unit}e((Ax+B*inv(x))/c). The zero m term is handled by its Ramanujan bound and divisor mean; nonzero m has a common dyadic interval independent of c-level and independent of beta. The smooth Fourier tail is paid by the original Gevrey test bound. This is ordinary rank-two Kloosterman, not the rank-three fixed-modulus kernel of P01.

C03 Apply the manuscript's two-cusp Kuznetsov/spectral inputs to the c-sum, retaining the exact positive direct-sum measure: Maass weight 1/cosh(pi t_j), holomorphic weight 1/(2pi), continuous measure dt/pi. The n-side coefficient is the packet beta_nu(n,z)=1_{(n,a)=1} beta(nu*n,z)e(-n/z), with nu|a^infty; the m-side interval and phase are common at every level z. The regular spectral large sieve, fixed-level exceptional bound and common-interval level-average exceptional bound are distinct inputs and must not be merged into one unqualified "spectral theorem". The packet cost is (|a|nu)^(vartheta/2) on each side, vartheta=7/32. The same original ON Hecke basis/Fricke transfer, cusp scaling and phase cancellation must be retained. No arbitrary level-dependent m phases or sparse amplified intervals are licensed.

C04 The source appendix's complete spectral polynomial is
 J^2 =
 sum_{nu|a^infty}(|a|nu)^vartheta
 { C(Y/nu+Z)(C+DZ)+|a|YZ } B_nu^2
 + { C(CD sqrt(Z))^(2vartheta)(Y+Z)^(1-vartheta)(C+DZ)^(1-2vartheta)+D^2YZ }B^2.
Here C,D,Y,Z are the source's four positive length parameters, not the local c or divisor d. This is the output of the regular direct-sum Cauchy plus exceptional packet return. With beta multiplicity B_nu^2<=x^eps(HS)^2 F/nu and B^2<=x^eps(HS)^2F, the prime-power packet divisor sum sum_{nu|a^infty}nu^(vartheta-1)=x^o(1) is paid. Substitute source scales D=UR, C=URS, Z=S^2, Y=UR^2S^3/V. The four polynomial monomials reduce to
 D0=U^2 R^2 S/x,
 D1=|a|^vartheta U Q R^2 S^5/x^2,
 D2=U^(1+2vartheta) Q R^(2+2vartheta) S^(5-2vartheta)/x^2,
with the remaining fourth monomial <=D1. The exact returned source inequality is
 |W_bare| <= (U^2/Q)x^eps{D0^(1/2)+[(1+|a|/x)D1+D2]^(1/4)}.
On the original scale gates D0<=x^(-8sigma), D1,D2<=x^(-15sigma), |a|/x<=x^kappa, kappa<=sigma/100, both branches yield the source's strict E3/E2 saving after the one five-variable phase-variation cost. This is a source-derived conditional return, not yet an accepted Lean F041 proof.

## D01–D04 route choice, atomic work queue and non-composability

D01 Primary closure route is C01–C04, i.e. the original W4 spectral object. The R95 fixed-modulus completion is retained as an independently proved local analysis branch, but not used as the primary closure route for the both-nonzero core. Do not add R95 cuts depending on c inside beta(y,z): they would make beta depend on the future spectral level, violating C01's common coefficient condition. Any use of R95 zero-axis savings in W4 would require a new reindexing proof showing the cutoff remains beta-independent; no such proof is claimed.

D02 Atomic inputs/outputs for the primary route:
1. Actual W3-to-W4 image: input original signed W3 labels and physical masks; output exact (b,c) image, with source fibre multiplicity. W3 count, W4 expansion and W4 fibre audits already verify local pieces; global signed block assembly remains.
2. Exact beta active support and L2: input (s1,s2,f,h1,h2) labels; output beta(y,z), diagonal y=0, off-diagonal y!=0 and B_nu bounds. W4 multiplicity audit verifies active fibre/L2 substeps; global block and nu-sum assembly remains.
3. Poisson split: input smooth b,c W4 block and beta; output m=0, common nonzero m blocks, exact Fourier tail. Need exact normalization and source-to-Lean binding for all c levels.
4. Regular spectrum: input common m interval, phase, beta_nu; output positive direct-sum Maass/holomorphic/continuous norm and its large-sieve bound.
5. Exceptional spectrum: input same ON Hecke/Fricke family, packet coefficients and common interval; output fixed-level and level-average exceptional bounds with exact cusp phase.
6. Height tail and Bessel test: input original transform and norm; output uniform absolute convergence and cutoff, including holomorphic/continuous components.
7. Polynomial return: input the two spectral inequalities and beta norms; output J^2, returned polynomial, and D0/D1/D2 exponent table.
8. Global E1/E2/E3 and F043 return: input occupied dyadic cells, actual signed labels and all four NumericGates; output the exact locked F041 and F043 consumer statements.

D03 The original appendix contains a complete analytic derivation of the spectral return, but formalization still requires binding each cited input to its exact statement, normalization, quantifiers and proof/receipt. R59 already records the same-family Fricke–Hecke commutation and source-normalization obligations; R68 identifies the restricted level-average target and rejects an overstrong all-packet improvement. Reuse these audited conclusions; do not reopen the overstrong packet target or invent a stronger unproved bound.

D04 F041 remains OPEN until the original eight ClassicalInputs, P43 source/receipt, global W2/W3/W4 assembly, actual E1/E2 signed returns and all NumericGates are kernel-accepted. F043 remains OPEN until general discrete word geometry beyond the current R71 class and complete P57/P01/P62 consumer closure. No new axiom or external theorem is introduced. No actual row census, no Lean edit/compile, no new accepted F formula. 15 nodes S01,P01–04,B01–03,C01–04,D01–04. construction_ready=false.
