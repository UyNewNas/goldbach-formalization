# R298 — native initial-series supplier and primitive cofactor aggregation
Baseline R297 b11c0e899b4bf46eaf99ea1edcfa30cc29f93061. DESIGN ONLY. Keep frozen 1106, S1/S2, actual rho/keep/tag, owner, physical masks and cutoffs, eight ClassicalInputs and hTail. No new external theorem, production edits or compile/kernel claims.

## A01 Actual initial continuous series located, not a new free identification
Read Part3ActualYoungCuspFamilyInitial blob 0fcd9abeba6325110d94c105063ac235e0526647 (parameterFamily_initial, cuspFamily_initial), Part3ActualParabolicNonzeroRows 27c362cd18014b6c8befb5accfdfc0bd143fc9ef (parabolic_nonzero_fourier, native_initial_fourier), Part3ActualSignedHorocycleMode b55e711bf14505a893854d0b54b491c7f705ff63 (testedMode_initial, testedMode_regularity), Part3ActualRegularEisensteinQuotient 07442c51366f452f4a39bff0ab792aedc78b2ee0 (descended, descended_projection, descended_critical), Part3ActualContinuousNativeQuotient 5b9a6d806d20c8fca0f647773c3f79bc83a36538. Exact source statements:
 parameterFamily_initial: for Re s>1, parameterFamily a s z = cuspEisenstein N (parameterFrame a) s z.
 cuspFamily_initial: for Re s>1, cuspFamily N (nativeFrameOrbit N g) s z = cuspEisenstein N g s z.
 Its proof explicitly uses youngCuspEquiv.apply_symm_apply and cuspEisenstein_eq_of_nativeFrameOrbit_eq, so all incoming labels are the actual same cusp orbits, not a freely chosen basis. native_initial_fourier consumes this theorem and the literal parabolic nonzero row computation. testedMode_regularity gives meromorphic on C minus {0,1}, differentiability for Re s>=1/2, s!=1. descended_critical identifies the actual quotientProfile, no alternate critical function. These are existing source declarations; no new acceptance or recompilation.

R297 frame transport can therefore start at actual cuspEisenstein, and no further Young/Cramer initial-series proof is needed on our side. To bind to registered classical S01/S05 use literal unit-leading y^s seed with the same effective parabolic quotient and normalized period-one frame. Check that any classical representative of the same incoming cusp changes frame only by Gamma equivalence and right translation, as R297; the incoming initial function is unchanged. A changed observing frame gives the exact e(n t0) phase, not arbitrary per-mode constants. With fixed incoming/observing cusp and signed nonzero n, compare classical nonzero Fourier integral to actual testedMode on Re s>1 via cuspFamily_initial. For classical meromorphic coefficient on connected common domain, uniqueness upgrades equality of initial germs to equality at each regular critical point. Use anchor_spec, continuedAt_physical_mode, nativeR_eq_geometric and critical_prefactor_norm_sq as in R297 to get same actual nativeR and printedR. One caveat: this round did not independently retrieve the defining cuspEisenstein coset summation or prove equality of the actual carrierPushforward and classical quotient measure, nor check a new external source version. Consequently classical seed normalization, quotient-measure identification, and actual Plancherel/classical source use remain explicit OPEN binding tasks; no assertion of complete continuous S01/S05. The original spectral trace still requires full Maass/holomorphic completeness and last geometry equality, not just positive-family inclusion. Original convergence consumers and no-extra-diagonal rule retained.

## B01 Primitive unit projector has a uniform harmonic L1 envelope over all f
Original N even, Q<=N^.599 (or .6), actual v(n) positive-support n<=C N, |v(n)|<=tau(n)^12, all nonzero n rough p|n => p>Y=N^(c0/(log log N)^3) by R292 source identity. Define for squarefree f coprime N
 K_f(n)=1/phi(f) sum_(chi mod f primitive) chi(N) conj(chi(n)).
 For f=1 empty local product is 1. For n not coprime f, K_f=0. For unit n, CRT and prime primitive-character orthogonality give
 K_f(n)=1/phi(f) prod_(p|f) [(p-1)1_(n congruent N mod p)-1]
       =sum_(h|f,h|n-N) mu(f/h) phi(h)/phi(f).
 Prime p=2 has no nonprincipal characters, so the corresponding unit factor is zero, formula still exact. Hence all n satisfy the positive envelope
 |K_f(n)| <= sum_(h|f,h|n-N) 1/phi(f/h).
 Here f squarefree implies h and f/h coprime. For n!=N, by f=h ell and dropping restrictions only in positive majorant,
 sum_(f<=Q,squarefree,(f,N)=1)|K_f(n)| <= tau(|n-N|) sum_(ell<=Q)1/phi(ell) <= C tau(|n-N|)(1+log Q)^2.
 For n=N use |K_f(N)|<=1 directly from number of primitive characters <=phi(f), so sum <=Q. The same bound holds if each summand additionally masked by (n,r)=1 for any r. This is an absolute envelope over the true primitive kernel; not a claim that it gives N/log savings by itself. Reuse R293 divisor mean/Cauchy (tau(n)^24 and tau(|n-N|)^2) to obtain
 sum_n |v(n)| sum_f |K_f(n)| <= C N log^C1 N + Q tau(N)^12 <= C' N log^C1 N
 for sufficiently large N, using selectable divisor subpower for n=N (Q<=N^.6). No loss N^eps on the main n!=N sum.

## B02 Sharpen R297 inducing-cofactor cutoff to polylog
R297 nonunit-deleted additive projection is exactly sum over squarefree coprime f,r, d=fr>H_A, of
  [sum_(t<=Q/(fr)) W(frt)/t]/[r phi(r)] * sum_n v(n) K_f(n) 1_((n,r)=1),
 retaining original active W (and restrict f>H_A after paid band if desired). Note f,r coprime by original squarefree d; no additional assumption. Use B01 positive envelope and absolute value of outer t harmonic <=1+log Q. For r>T, T=(log N)^B,
 |tail| <= C log N * (sum_(r>T)1/(r phi(r))) * [N log^C1 N + Q tau(N)^12]
 <= C N log^C2 N /sqrt T,
 using r/phi(r)<=tau(r)<=2sqrt(r) and R293 tail. Choose B sufficiently large for any requested fixed owner log accuracy, before all owners. This improves R297 r>=N^.051 to ALL r>log^B N with no conductor large sieve and no extra power loss. For retained r<=T, eventually T<Y and every prime dividing r is <=T, so original v(n)!=0 implies (n,r)=1 AUTOMATICALLY. Thus the induced masks can be removed exactly here, even for the small prime attachment. If restrict f>H_A, d>H_A automatic; all t/W physical cuts retained. Then weighted primitive sum becomes
 sum_(f>H_A) [sum_(r<=T,(r,f)=1) 1/(r phi(r)) sum_(t<=Q/(fr)) W(frt)/t] * sum_n v(n) K_f(n).
 Restore the r>T terms with no r-mask at the SAME cost by B01, since mask only reduced envelope. On squarefree physical q=f m, W zero elsewhere, r|m and t=m/r; exact Euler identity gives sum_(r|m)1/(r phi(r) t)=(1/m)sum_(r|m)1/phi(r)=1/phi(m). This yields the aggregate weight in B03. No assumption W multiplicative.

## B03 Direct and cleaner route from original high multiplicative conductor remainder
R289 already pays low and middle multiplicative conductors, retaining physical q>H* and f>H* with H* the actual R289 log-sqrt internal threshold (can choose smaller for more log budget; original R_N,D_N unchanged). Do not need additive projection or R297 internal H_A for this route. For each q=f m squarefree coprime N, conductor f primitive characters induce uniquely modulo q, and original bdhAmplitude alpha,beta with full q-unit masks gives exact kernel form
 S_high=sum_(f>H*) sum_(m<=Q/f,(f,m)=1,squarefree,(m,N)=1) W(fm)/phi(m) * sum_n v(n) K_f(n) 1_((n,m)=1).
 Here W includes original physical cutoff, active highCells minus physicalEligibleCells, rank sign, small attachment, and unitSlotLegal etc; use original owner exact W and unique product identities. The 1/phi(f) factor is already in K_f. This identity uses original character lifting, not a replacement of signed W or alpha/beta.

Delete m-unit mask by a direct harmonic estimate: for nonzero v(n), p|n implies p>Y. For n!=N, union bound over p|n and squarefree m with p|m yields
 sum_(m<=Q,squarefree,(m,n)>1) 1/phi(m)
 <= sum_(p|n,p>Y) 1/(p-1) sum_(ell<=Q/p)1/phi(ell)
 <= C (log N)^3/Y.
 For n=N there is no bad term at all because (m,N)=1. Combining with B01,
 |mask deletion error| <= C N (log N)^C3 /Y,
 arbitrary fixed log accuracy. The factorized f-unit mask is preserved exactly within K_f, not dropped. This method does not require f and m independently varying in actual W: all restrictions dropped only in positive error bound. Original v remains full actual unfiltered convolution, so no auxiliary SW is asserted for filtered coefficients.

Consequently original above high-conductor remainder at each owner is reduced to the following MAIN-FREE primitive conductor sum:
 S_prim = sum_(f>H*,squarefree,(f,N)=1) W_eff(f) * P(f),
 W_eff(f)=sum_(m<=Q/f,squarefree,(m,fN)=1) W(fm)/phi(m),
 P(f)=sum_n v(n) K_f(n)
     =1/phi(f) sum_(chi primitive mod f) chi(N) A_f(chi) B_f(chi).
 This direct route and restored R297 additive route have the same algebraic aggregate shape, though the internal f cutoffs need not coincide; differences in a paid intermediate band can be handled by R289 with appropriate log costs, not asserted identical unconditionally. |W_eff(f)|<=C log^2 N, exact signed weight retains all actual tag/owner masks. No pointwise cancellation of W_eff asserted, since primitive q=f case m=1 survives. If original f>H* band then m<=N^.099+o(1), but no assumption m short polylog in direct route; only R297's inner additive inducing r was truncated. Do not confuse m=q/f with r=d/f. The B02 polylog bound did NOT pay all m>polylog in original conductor representation: 1/phi(m) tail is harmonic, not summable. This distinction is essential. No new external premise.

## B04 Remaining actual target and limit of positive bounds
Using exact P(f) and actual W_eff(f), need |sum_(f>H*) W_eff(f) P(f)|<=N/log^A N uniformly before every original owner/mode. B01 only supplies N log^C positive envelope; conventional shell likewise still loses D sqrt N for f~N^.599. Neither pays genuine signed cancellation. Aggregating over f with actual W_eff preserves full target (up to explicitly budgeted errors), allows direct pursuit of factorability of effective W or primitive-character correlations without cofactor-unit masks, and bypasses attachment partition or additive denominator loop. Need actual analytic cancellation, not new external conclusion-type premise or change of physical masks. Original 13-owner/36 log^2/log^14 costs paid by requesting sufficiently high fixed A; no rank census.

## Terminal
F041 actual initial continuous series supplier located and concrete chain to critical row, classical measure/Plancherel and trace binding still OPEN. F043 R297 additive inducing r tail sharpened to polylog, direct original high conductor cofactor-unit mask deletion and exact effective primitive f weight aggregation designed. Remaining primitive signed cancellation and hTail OPEN. No production edits, external additions, Lean compilation/kernel acceptance or complete formula closures. construction_ready=false.