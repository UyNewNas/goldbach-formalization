# F086 V85 — direct Weil route for a certified subregion of the high Medium off-diagonal
DESIGN ONLY. Baseline V84 0cf94059a8688a806a4384aeb9416b7e05b732d7. Preserve original S1 E=false ALL16 H248 n48 B48 K0 and actual joint rho. No Lean changes, builds, numerical replay, new external input, or whole-formula closure. GitHub branch searches for f041/mainline-b and commit search F041 returned empty in this session, so no newly proved B supplier was verified. This is a supplementary sufficient estimate for the literal native IV high Medium family, using only the already registered complete Weil input. It is not a replacement for full F041.

## 1. Exact input from the frozen manuscript
Read paper/release-20261106/en/analytic-appendix.tex at release/20261106-aixiv: ana:inverse-completion, ana:W4-expansion, ana:beta-definition, ana:off-diagonal-kernel, ana:bare-Cauchy-factor, ana:scale-substitution, ana:ratio-table, ana:phase-variation and ana:E2-final. Original W4 positive square has off-diagonal kernel
 K = sum_(y!=0,z) beta(y,z) sum_(b,c;(c,bz)=1) psi(b/B)psi(c/C)e(a*y*inverse(z*b)/c).
Here B<=O(UR), C<=O(URS), z=s1*s2, y=f(h1*s1-h2*s2), |f|~F<=O(U/Q), 0<|h_i|<=H<=x^o(1) QR²S²/V, s_i~S, Q=Q1, R~rough Q3, S~rough Q2, x=UV, a=N, theta=7/32. In the original dyadic b,c decomposition, all nonempty b~B, c~C satisfy B<=O(UR), C<=O(URS); B need NOT be <=C to use the estimate below. Each beta is independent of b,c and the later Poisson variable, and bounded in absolute value by its actual tuple count. W4 diagonal already has the frozen D0 ratio. No changes to actual packet or to exact source phase.

## 2. Atomic elementary bound for the nonzero kernel
R85-01 inputs fixed nonzero integers a,y, positive integer z, c>=1 with gcd(c,z)=1, smooth fixed psi, B>=1/2. Set A_c=a*y*inverse(z) mod c. Then gcd(A_c,c)=gcd(a*y,c). Apply the manuscript's existing inverse-completion estimate ana:inverse-completion (Poisson + registered complete Weil) to the b sum:
 |sum_(b;(b,c)=1) psi(b/B)e(A_c inverse(b)/c)| <= Cpsi [tau(c)^2 sqrt(c)+(B/c)gcd(a*y,c)].
This is a uniform estimate including B/c<1 and zero Fourier frequency. For clarity, the nonzero frequency term follows by bounding |S(m,A_c;c)|<=tau(c)sqrt(c) sqrt(gcd(m,A_c,c)); expand gcd root by divisor sum over d|gcd(A_c,c), d|m, and use sum_(m!=0,d|m)(1+|m|B/c)^-2<=2c/(Bd). Sum d^-1/2<=tau(c). Multiply B/c. For the zero term use Ramanujan bound gcd(A_c,c). c=1 harmless (the formula also has the correct trivial unit estimate).
R85-02 inputs R85-01, c on smooth support [C/2,5C/2], C>=1/2, a*y polynomially bounded and nonzero. Sum the nonzero frequency estimate over O(C) integers: O_epsilon(C^(3/2) x^epsilon) by fixed divisor bound. Zero frequency: sum_(c~C) gcd(a*y,c)/c <= O(sum_(d||a*y|,d<=5C/2) phi(d)/d) <= O(tau(|a*y|)); use gcd(a*y,c)=sum_(d|a*y,d|c)phi(d) and count multiples <=(5C/2)/d on full positive interval; 1/c<=2/C. Thus absolute kernel bound per y,z is O_epsilon(x^epsilon(C^(3/2)+B)). No a^theta cost here. Coprimality (c,z)=1 can be dropped ONLY after the absolute bound; it does not change the gcd identity on retained c. No assertion of a pointwise bound for the complete sum without the zero term.
R85-03 beta L1: by triangle in ana:beta-definition,
 sum_(y!=0,z)|beta(y,z)| <= (#s1)*(#s2)*(#h1)*(#h2)*(#f) <= O(S² H² F).
The original weights are one-bounded up to fixed normalization constants. This bound includes all dyadic restrictions and signs, no assumption of beta cancellation. Therefore |K| <= x^epsilon S² H² F (C^(3/2)+B). Since U,R,S>=1 (or fixed lower dyadic endpoints >=1/2, absorbed in constants), B<=O(UR) <= O((URS)^(3/2)), C<=O(URS). Uniformly on original dyadic blocks,
 |W4_nonzero| <= x^epsilon H² S² F (URS)^(3/2).
Use only original W4 expansion and triangle over its O(log^J x) blocks. Do not apply triangle to original signed AP before dispersion.

## 3. Return to original scales and exact extra gate
R85-04 substitute F<=O(U/Q), H<=x^o(1) QR²S²/V into the last bound and original Cauchy factor U/(Q R S^(3/2)). The normalized square is
 [U/(Q R S^(3/2))]^2 |W4_nonzero| / (U²/Q)^2
 <= x^epsilon H² S² F (URS)^(3/2)/(U² R² S³)
 <= x^epsilon Q U^(1/2) R^(7/2) S^(9/2)/V²
 = x^epsilon D_W,
 D_W=Q U^(5/2) R^(7/2) S^(9/2)/x².
Consequently |W_bare| <= (U²/Q) x^epsilon (sqrt(D0)+sqrt(D_W)), with D0=U² R² S/x, including original zero-difference part. This bound is independent of the returned spectral polynomial. No extra fourth root: direct K was bounded, not its squared norm.
R85-05 impose the EXTRA sufficient gate D_W<=x^(-8sigma). Use the actual q1,Q2,Q3 endpoints to check a stronger directly computable gate
 Q1 U^(5/2) Q3^(7/2) Q2^(9/2) <= x^(2-8sigma).
All powers nonnegative, rough R,S <= O(Q3),O(Q2), so fixed dyadic constants and original small-factor subpower can be absorbed in x^epsilon. Original D0<=x^(-8sigma) likewise. After actual five-variable retained-phase cost x^(5kappa+o(1)), with kappa<=sigma/100, both terms have exponent <=-4sigma+5kappa+epsilon; choose total selectable loss including small d and one extra D normalization <=sigma/10. Then |E3(d)| <= (U²/Q)x^(-sigma/2) with room to pay that normalization, and harmonic sum in d as original ana:E2-final gives |E2| <= (U²/(DQ))x^(-sigma/2). In fact stronger exponent possible; preserve manuscript target. With unchanged E1 and principal dispersion inputs, original arbitrary log saving follows for this subfamily. This does not prove E1/principal or the prior W4 reduction; use their original proof obligations, not a new premise. D_W criterion uses no unknown spectral estimate.
R85-06 exact rational inequality in log coordinates: let u=log_x U, a1=log_x Q1, a2=log_x Q2, a3=log_x Q3, t=a1+a2+a3. Then extra gate equivalent to
 (5/2)(u-a1)+(7/2)t+a2 <= 2-8sigma.
This is a simple affine test. Partition entire actual high Medium family by this test or its strict complement. Classification uses only outer dyadic lengths, not individual moduli, Fourier frequencies or coefficients; no new coefficient mask is required. All family constants stay uniform. Apply direct Weil route on passing blocks, original F041 route on complement. This is an optional proof optimization, not a new requirement on F086.

## 4. Nonempty test region and rigorous obstruction to claiming total coverage
R85-07 rational abstract examples with alpha=log_x N=1 and sigma=1/10000, kappa=0; selected zeta may be smaller in actual calls and sigma here illustrates geometric feasibility only (sigma=zeta/2000 and zeta<=1/128 in the actual family, so use sigma=1/1000000 and zeta=1/500 for literal illustrative scales). With latter parameters:
 passing exponents (u,a1,a2,a3)=(12/100,10/100,12/100,28/100): t=1/2, u in actual medium interval, first gate a1<u-sigma; second exponent .92, third 1.59875, fourth 1.5025 (exact fourth 1.5025); direct exponent (5/2)u+a1+(9/2)a2+(7/2)a3=1.92 <2-8sigma.
 failing exponents (20/100,19/100,19/100,19/100): t=.57, first strict gate, second .97, third 1.93875, fourth 1.8075; direct exponent 2.21>2. Thus the four existing gates plus V84 high support and physical cap do NOT imply direct Weil gate. The examples are abstract exponent assignments, not evidence that those actual endpoint words exist. They prove only logical non-implication of the numerical inequalities. No numerical completion percentage, no claim actual complementary family empty.
R85-08 define remaining spectral obligation for actual native high family with failing gate:
 q1*q2*q3 lower dyadic product>N^(.49)/8, original full admissibility and fixed tensor/HB/SW, and (5/2)(u-a1)+(7/2)t+a2>2-8sigma.
Require actual signed E2 estimate after literal phase, or equivalent original signed Medium norm. If a future actual endpoint audit certifies empty complementary family, then this route plus all prior E1/principal obligations can replace spectral estimate for this receiver only. Without such proof it remains OPEN. Do not infer from rank, mean, or numerical atom coverage alone.

## 5. Scope and status
R85-01–04 exact mathematical Weil/triangle calculation conditional on frozen W4 reduction and registered Weil. R85-05–06 certified sufficient additional gate and uniform branch design. R85-07 explicit non-implication witness. R85-08 unclosed actual complementary high spectral family. No new external theorem or source code. No actual count of classified root charts was run. Terminal I fixed n48, II compact density, III zero-tag fallback signed AP, IV high ordinary signed AP all still open globally. design_complete=false; construction_ready=false; kernel_accepted=false. Next: exploit actual endpoint constraints or sharper non-diagonal bound on the complement; no repeated V83/V84 geometry.
