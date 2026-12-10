# F086 v1 — P09.T17–23 / P13.F13–23 collision and Fourier moment leaf design

Design-only continuation of 09baa428640bc5794da11f424762cea85e696ceb. No Lean source changes, no compilation, no new accepted nodes. Scope is original F086 joint U10+U11 and its actual S1 consumer, not a new number-theoretic theorem. Original F086 lock: 1,190,700 ordered rows, one common effective minimum upper envelope. Preserve same coefficient, complete negative domain, signed progression and primitive mean, original cap, and original stored endpoints. Source: chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa/proof-library/source/distribution-prime-product-completion-20261010.txt, blob 5e59d2881181b29446e5786584d6442e7a96fe04, lines 31–54, 119–172, formulas (T),(C),(F). In particular the manuscript explicitly uses fixed divisor powers on nonsquarefree relaxed support.

## 1. Source reuse and exact input boundary

- DivisorMomentBudget.lean @ blob 0ebeac3a0f8a4ca6f608e28e0fbc24b13b1e928a: sum_arithmeticFunction_mul_le, arithmeticFunction_pow_nonneg, sum_arithmeticFunction_pow_succ_le; usable candidate general finite convolution lemmas. Its halfProductDensity_pow_sixteen_apply_of_squarefree and sum_divisor_fourth_moment_le_log require squarefree support and cannot pay the relaxed coefficient. Source read, object/axiom receipt not established.
- Part3ShiftedTauFiniteInterval.lean @ blob 9049be54d1d2c96805262d16b55c3e81b4e76: ImbalancedChen.Part3.ElementaryShiftedTau.shifted_tau_Icc_sum_le. Actual input K>=2, x>=1, kappa>=0, a:Int, |a|<=x^(1+kappa), actual carrier 1<=v<=floor(6x), v != a. Output explicitly stated in section 5. This file says SOURCE ONLY/HOLD; import Part3ElementaryE1RealEndpoint and actual compiled dependency must be verified before acceptance.
- Part3DistributionTargets.lean @ blob 178e0fa5acc4f1c5b77b1ff0a3d6b933c9ef3fe6: factorCarrier is closed Icc, therefore half-open ownership restriction must be inside gamma, not inferred from carrier. MediumAtom.signedError, RestrictedMediumObligation and primeProductSignedError retain the exact signed/primitive mean. These are definitions, not evidence for the missing medium root.

Notation only (not new Lean definitions): tau(n)=number of positive divisors for n>=1; d_k(n)=number of ordered positive k-factor tuples of product n; L(D)=1+log D for real D>=1; D_mod is the complete actual relaxed modulus upper bound, distinct from Fourier derivative norm D_w. Let T=N, rough threshold Y=T^omega with fixed omega>0, positive complete integer b<=cT in the collision step, and x local scale in the Fourier step. Fixed divisor exponents J,R and fixed logarithm exponents determined by the original finite HB slots/atoms before choosing kappa, H, N. Constants independent of T, b, q, sign and Fourier heights. All inequalities below are on n>=1; never use tau(0).

## 2. P09.T20 / P13.F21 shared finite harmonic bound — exact mathematical leaves

Each row has a single output, all direct mathematical inputs, and a proof operation. A Lean name is not invented for an unverified library lemma. Exact formal types/Mathlib lookup and receipt audit are separate open input-binding obligations, not mathematics established by the file.

| leaf | direct inputs | single output / derivation |
|---|---|---|
| P09.T20.01 | p prime; a natural exponent | tau(p^a)=a+1: positive divisors are p^i, 0<=i<=a, using prime-power divisor classification |
| P09.T20.02 | k>=1, a>=0; product p^a; unique prime factorization | d_k(p^a)=number of k-tuples of nonnegative exponents summing to a, by mutually inverse exponent/product maps |
| P09.T20.03 | J>=0, a>=0, vector (e_1,...,e_J) in [0,a]^J | for each t=1,...,a set S_t={j:e_j>=t}; define c_S=# {t:S_t=S} for all 2^J subsets S |
| P09.T20.04 | T20.03, disjoint subset fibres | sum_S c_S=a, by partition of {1,...,a} |
| P09.T20.05 | T20.03, integer e_j between 0 and a | e_j=sum_{S containing j} c_S, by counting exactly t<=e_j |
| P09.T20.06 | T20.04–05, T20.01–02, k=2^J | (a+1)^J<=d_k(p^a), by injectivity of e->c and finite cardinality; a=0,J=0 included |
| P09.T20.07 | n>=1, unique factorization, exponent allocation independent across primes | tau(n)^J<=d_(2^J)(n), multiply T20.06 over primes, empty product n=1 |
| P09.T20.08 | n>=1, Euler totient product | n/phi(n)=prod_{p\|n}p/(p-1)<=prod_{p\|n}2<=tau(n); phi(n)>0 including n=1 |
| P09.T20.09 | T20.07 for J+1, T20.08, n>0 | tau(n)^J/phi(n)<=d_(2^(J+1))(n)/n |
| P09.T20.10 | D_mod>=1, k>=1, tuple product positive <=D_mod | every coordinate <=D_mod; sum d_k(n)/n over 1<=n<=D_mod <= (sum_{a=1..floor D_mod} 1/a)^k, by nonnegative finite tuple enlargement |
| P09.T20.11 | D_mod>=1 | sum_{a=1..floor D_mod} 1/a <=1+log D_mod, by sum-integral for decreasing 1/t, including D_mod=1 |
| P09.T20.12 | T20.09–11, k=2^(J+1) | sum_{1<=q<=D_mod} tau(q)^J/phi(q)<=L(D_mod)^k |
| P09.T20.13 | T20.07, T20.10–11 | sum_{q<=D_mod} tau(q)^J/q<=L(D_mod)^(2^J) |
| P09.T20.14 | T20.13, q<=D_mod | sum_{q<=D_mod} tau(q)^J<=D_mod L(D_mod)^(2^J) |

Reuse convolution powers of the positive harmonic arithmetic function if already available; T20.10 is the exact tuple proof of the same inequality. No need to implement a second independent harmonic framework. The same proof covers J=0; no new external number-theoretic input.

## 3. P09.T17–23 collision paid with all divisor weights, no squarefree shortcut

First bind actual relaxed coefficient: three group factors one-bounded on all positive integers, scalar norm C_atom fixed before T (T09/T24), and complete support <=D_mod. Each triple of product q is determined by its first two divisors, so abs(relaxed rho(q))<=C_atom*tau(q)^2 for this tensor (additional already present fixed divisor/log factors must be multiplied, not dropped). To use D_mod<=T^Theta, show support of the *relaxed* tensor itself satisfies it. Original rho support alone does not imply this; an extra sharp product cutoff would break the factorized medium call. This support join is still OPEN at G24/T16. Likewise beta squarefree and disjoint from rough primes must be bound to actual beta, not assumed from norm<=1.

| leaf | direct inputs | single output / derivation |
|---|---|---|
| P09.T17.01 | original rho = relaxed rho times original global rough squarefree filter; actual small beta squarefree/disjoint | difference supported on q divisible by p^2 for a rough p>=Y |
| P09.T17.02 | T17.01 and exact common coefficient | abs(difference)<=abs(relaxed rho) on that carrier, zero outside |
| P09.T18.01 | q=p^2 m, m>=1, prime exponent decomposition | tau(q)<=3*tau(m): (v_p(m)+3)<=3*(v_p(m)+1); other prime factors unchanged |
| P09.T18.02 | T18.01, T20.08 applied to q, J>=0 | tau(q)^J/phi(q)<=3^(J+1)*tau(m)^(J+1)/(p^2*m) |
| P09.T18.03 | T18.02, q<=D_mod, T20.13 with J+1 | sum_{q<=D_mod,p^2\|q} tau(q)^J/phi(q)<=3^(J+1)*L(D_mod)^(2^(J+1))/p^2 |
| P09.T18.04 | T18.01, T20.13 with J | sum_{q<=D_mod,p^2\|q} tau(q)^J/q<=3^J*L(D_mod)^(2^J)/p^2 |
| P09.T18.05 | T18.04, q<=D_mod | sum_{q<=D_mod,p^2\|q} tau(q)^J<=D_mod*3^J*L(D_mod)^(2^J)/p^2 |
| P09.T19.01 | Y>=2, primes subset positive integers | sum_{p>=Y} p^-2<=sum_{n>=ceil Y} n^-2<=1/(ceil Y-1)<=2/Y, by integral comparison |
| P09.T19.02 | T17.01, nonnegative weights, finite union bound, T18.03,T19.01 | collision reciprocal-totient weighted sum <= 2*3^(J+1)*L(D_mod)^(2^(J+1))/Y |
| P09.T19.03 | same union bound, T18.04,T19.01 | collision reciprocal-q weighted sum <=2*3^J*L(D_mod)^(2^J)/Y |
| P09.T19.04 | T19.03,q<=D_mod | collision unweighted divisor sum <=D_mod*2*3^J*L(D_mod)^(2^J)/Y |
| P09.T21.01 | fixed integer m HB slots; b>=1; each slot abs coeff<=fixed polylog (actual HB log factors) | count ordered factor tuples of product b<=tau(b)^(m-1) for m>=1: choose first m-1 divisors of b, last determined; m=0 is only b=1 |
| P09.T21.02 | fixed r>=0, delta>0; prime factorization | tau(b)^r<=C_(r,delta)*b^delta uniformly b>=1: for p>=2^(r/delta), (a+1)^r<=2^(ra)<=p^(delta a); for finitely many smaller primes, sup_a (a+1)^r/p^(delta a) finite since exponential dominates polynomial; multiply finite constants |
| P09.T21.03 | T21.01–02, b<=cT, fixed log weights | complete coefficient abs A(b)<=C_delta*T^delta for every fixed delta>0 eventually (use delta/2 for divisor and remaining delta/2 for log) |
| P09.T21.04 | q>=1, complete integer carrier 1<=b<=floor(cT), residue T | number with b=T mod q<=cT/q+1, by injective consecutive quotient indices; includes b=T |
| P09.T21.05 | T21.03–04, exact signed progression, T19.03–04, coefficient envelope C log^B(T)*tau(q)^J | collision progression abs <= C' T^delta*(T+D_mod)*polylog(T)/Y |
| P09.T22.01 | T21.03, carrier <=cT | complete mass <= c C_delta*T^(1+delta) |
| P09.T22.02 | T22.01, primitive indicator<=1, T19.02, same modulus envelope | collision primitive mean abs <= C' T^(1+delta)*polylog(T)/Y |
| P09.T23.01 | T21.05,T22.02, triangle, D_mod<=T^Theta,Theta<1 | total collision error <=C'' T^(1+delta-omega)*polylog(T) |
| P09.T23.02 | T23.01, choose delta=omega/4; fixed polylog <=T^(omega/4) eventually | total <=C''' T^(1-omega/2), hence O_A(T/log^A T) for each fixed A |

Do not claim P09 passed: T17.01–02, T21.01 exact HB coefficient envelope, complete relaxed support and actual fixed exponents still need source binding. This explicitly expands the arithmetic inference previously left in T20–23. Original (C) follows without assuming a nonsquarefree moment as new axiom. The bound is only for dropping global rough squarefreeness in discrepancy estimation, not a replacement for physical density or counting weights.

## 4. P13.F08–13 Fourier constants and exact convention

For w:C_c^infty(R^m,C), w_hat(xi)=integral w(z) exp(-i xi dot z) dz, let D_w=sum_{S subset [m]} integral |partial_(2S) w(z)| dz. m>=1 fixed (m=0 identity, no tail). Derivative mixed order <=2m, fixed support volume; actual P13.F03–07 remain a required input, not inferred from smoothness alone.

| leaf | direct inputs | single output / derivation |
|---|---|---|
| P13.F08.01 | compactly supported smooth w; fixed other coordinates; bounded interval enclosing support | integration by parts once: integral partial_j w exp(-i xi_j z_j)=i xi_j integral w exp(-i xi_j z_j); endpoint zero |
| P13.F08.02 | F08.01 applied to partial_j w | integral partial_j^2 w exp(-i xi_j z_j)=-xi_j^2 integral w exp(-i xi_j z_j) |
| P13.F08.03 | F08.02, compact support integrability, Fubini | Fourier[(1-partial_j^2)w]=(1+xi_j^2) w_hat |
| P13.F09.01 | smooth mixed derivatives commute | product_j(1-partial_j^2)w=sum_S (-1)^\|S\| partial_(2S)w |
| P13.F09.02 | F08.03,F09.01 | product_j(1+xi_j^2) w_hat is transform of finite mixed derivative sum |
| P13.F09.03 | F09.02, norm integral triangle, phase norm=1 | \|w_hat\|<=D_w product_j(1+xi_j^2)^-1 |
| P13.F10.01 | real antiderivative arctan and endpoint limits | integral_R (1+t^2)^-1 dt=pi |
| P13.F10.02 | F09.03,F10.01,Tonelli nonnegative | integral \|w_hat\|/(2pi)^m<=D_w/2^m |
| P13.F11.01 | actual standard Fourier transform uses exp(-2pi i eta dot z) | w_hat(xi)=Fourier_std(w)(xi/(2pi)) by literal phase identity |
| P13.F11.02 | F11.01, exact standard Fourier inversion at z, w continuous and both w, Fourier_std(w) integrable, Lebesgue linear scaling | w(z)=(2pi)^(-m) integral w_hat(xi) exp(i xi dot z) dxi; substitute xi=2pi eta, determinant (2pi)^m |
| P13.F13.01 | H>0 | integral_{\|t\|>H}(1+t^2)^-1 dt<=2/H by comparison with t^-2 |
| P13.F13.02 | F09.03,F10.01,F13.01, complement cube union of m coordinate tails | normalized omitted L1 <= m D_w * 2*pi^(m-1)/((2pi)^m H)<=m D_w/H |
| P13.F13.03 | F11.02,F13.02, phase norm=1 | sup_z \|w(z)-w_H(z)\|<=m D_w/H |

No new Fourier library intended. Need exact pinned-Mathlib theorem signatures/normalization for F08.01 and F11.02 (including Euclidean coordinate measure), Fubini and change of variables. Until they are supplied and actual w derivative envelope instantiated, this is mathematical derivation design only. F11.02 is not an approved external axiom.

## 5. P13.F15–23 shifted moment and tail after complete modulus sum

Input from original source: fixed J,R, original complete HB coefficient |A(b)|<=tau(b)^R log^B x, modulus envelope <=tau(q)^J log^B1 x on actual relaxed cap, b positive <=floor(6x), |a|<=x^(1+kappa), a=T positive integer. If actual local scale gives a larger constant than 6, bind a valid rescaling before using the existing shifted supplier; do not silently alter scale of NumericGates. Shifted source identity and actual Fourier w bounds are still mandatory.

| leaf | direct inputs | single output / derivation |
|---|---|---|
| P13.F15.01 | b != a, q>0, b congruent a mod q | q divides positive \|b-a\| |
| P13.F15.02 | F15.01, q divides n>0 | tau(q)<=tau(n) by divisor subset |
| P13.F15.03 | F15.02, number of divisors tau(n), modulus envelope | sum_{q: b congruent a mod q} \|rho(q)\|<=log^B1 x*tau(\|b-a\|)^(J+1) times fixed constant |
| P13.F17.01 | actual shifted carrier b<=floor(6x), b != a; Cauchy-Schwarz | sum tau(b)^R tau(\|b-a\|)^(J+1) <= sqrt(sum tau(b)^(2R) * sum tau(\|b-a\|)^(2J+2)) |
| P13.F17.02 | P09.T20.14 with D_mod=6x,J=2R | first sum <=6x L(6x)^(2^(2R)) |
| P13.F17.03 | P09.T20.07 with J=2J+2, K=2^(2J+2)>=2; exact identity d_K=fouvryTau K on positive naturals | second sum <= sum fouvryTau K (natAbs(b-a)); source identity/type binding remains OPEN |
| P13.F18.01 | shifted_tau_Icc_sum_le, F17.03, x>=1,kappa>=0, \|a\|<=x^(1+kappa) | second sum <=2K[6x L(Z)^(K-1)+Z^(1-1/K)L(Z)^(K-2)], Z=7*x^(1+kappa) |
| P13.F18.02 | fixed K>=2, 0<=kappa<=1/(2K) | (1+kappa)(1-1/K)<=1-1/(2K), expand and bound kappa(1-1/K)<=1/(2K) |
| P13.F18.03 | F18.02, x>=1 | Z^(1-1/K)<=7*x^(1-1/(2K))<=7*x |
| P13.F18.04 | Z as above, x>=1, kappa fixed and <=1/(2K) | L(Z)<=C_K L(x), expand log of product/rpow |
| P13.F19.01 | F18.01,03,04 | second sum <=C_K*x L(x)^(K-1) |
| P13.F19.02 | F17.01–02,F19.01 | mixed moment <=C*x L(x)^E for fixed E=2^(2R)+K (conservative integer exponent, x>=1) |
| P13.F20.01 | b=a, fixed coefficient exponents and modulus cap <=x^Theta_loc, Theta_loc<1, P09.T21.02 | center progression mass <=C_delta*x^(Theta_loc+delta) for any fixed delta>0: sum modulus weights by T20.14 or pointwise, actual a<=x^(1+kappa) changes divisor exponent only, choose component deltas before x |
| P13.F20.02 | F20.01, delta=(1-Theta_loc)/2 | center <=C*x; no evaluation of tau(0) |
| P13.F21.01 | P09.T20.12, modulus envelope and D_mod<=x^Theta_loc | sum \|rho(q)\|/phi(q)<=C L(x)^(B1+2^(J+1)), for actual relaxed support including nonsquarefree q |
| P13.F21.02 | \|A(b)\| envelope, T20.14 for R, D_mod=6x used just as summation endpoint | sum_b \|A(b)\|<=C x L(x)^(B+2^R) |
| P13.F21.03 | F21.01–02, primitive indicator<=1 | complete primitive mean mass <=C x L(x)^(B+B1+2^R+2^(J+1)) |
| P13.F22.01 | F15.03,F19.02,F20.02,F21.03, exact error operator | absolute complete progression plus primitive-mean mass <=C x L(x)^E' for E'=max(B+B1+E, B+B1+2^R+2^(J+1),0) |
| P13.F22.02 | F13.03, actual D_w<=C L(x)^K_w, F22.01 | tail <=C' x L(x)^(E'+K_w)/H; finite linear operator, bound only after complete modulus sum |
| P13.F22.03 | any desired A>0, H=L(x)^L_H, fixed integer L_H>=A+E'+K_w+1 | tail <=C' x L(x)^(-A-1) <=C' x/log(x)^A for x>=e |
| P13.F23.01 | actual retained uniform local estimate for every \|xi_j\|<=H, F10.02, F14 finite integration identity | retained error <=D_w/2^m times uniform local error, not H^m times error |
| P13.F23.02 | F23.01, D_w bound, local accuracy chosen >=A+K_w+1, F22.03 | required x/log(x)^A smooth chart error, with one common eventual threshold |

The actual common kappa cap must imply F18.02 for the derived K. Otherwise return to the original parameter ordering and prove compatibility, not tighten a frozen parameter by assumption. P13.F17.03 requires exact d_K/fouvryTau identity or an existing pointwise majorant theorem. Both sides use exact b != a carrier; center payment uses actual relaxed support, including D_mod and factorization. The complete primitive mean is charged separately, not discarded.

## 6. Dependency and freeze status

New expanded edges: T20.01–14 -> T18.01–05/T19.01–04 -> T21.01–05/T22.01–02 -> T23.01–02; T20.07/14 -> F17.02–03 -> F18.01–04 -> F19.01–02; T20.12/14 -> F21.01–03; F08.01–03 -> F09.01–03 -> F10.01–02/F11.01–02/F13.01–03 -> F22.01–03/F23.01–02. Exact previous IDs retained. No edge from sharp P07 residual to smooth PP.

Remaining blocking input joins: G06/G11/G15–17/G23–24 fixed whole-box licenced constructor; T11/T12 overlap/order wall; T16/T17 actual same coefficient and complete relaxed support; actual HB coefficient exponent and chart scale; actual fouvryTau identity and pinned source receipts; F03–07 concrete mixed derivatives and F08/F11 exact library type binding; P15.M14 shared B real spectral estimate; P07 sharp arithmetic boundary or independently licensed positive count transfer; E09/E10/H248 action proof/actual density; n48 exact witness bytes and complete D/F/R joint endpoint. No claim all atomic inputs are listed at the F086 root; no complete verified acyclic construction DAG. Do not start Lean construction. NOT FROZEN / NOT READY; zero F086 formula closures, zero new compiled/accepted proofs.
