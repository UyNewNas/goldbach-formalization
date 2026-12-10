# F086 V23 — fixed n48 policy actual-count terminal, closed-anchor transfer and exact S1 receiver

Baseline 7db0a0cc87309d454b1e56895f22e1e3463f2298. DESIGN ONLY. Freeze original K0=67619/10000, a=417/5000,h=19/125,d=59/250, H248, both complete ordered domains, savedU1011=408427750921032759710349/2^79. V19 H248 numeric witness and V22 n48 numeric witness retained. No numeric rerun, no Lean source/build. S1 E=false only; paired S2 receiver and mask restoration not part of this construction. Original 1106 target not rewritten.

## 1. Exact ABI audit (actual source, not acceptance receipts)

- short:docs/FORMULA_LOCK_1106.md F084–F086 S1-SCOPED, complete negative domain, joint U10+U11; F093–F099 S2 only.
- CurrentChenUpsilon1011JointOverlapFiniteMean.lean c463a24e57d01724d0f25de449c7042e599d21a5: jointSelector, joint_carrier_order, joint_band_and_mask, jointSelector_eq_original_union, currentChenUpsilon10_add_11_eq_joint_source (used by currentChenUpsilon1011_joint_upper). For N>=1, exact sum of actual chenSiftedQuotientPrimeSource N (multiplier t) (t.1.2 : R). Label t is ascending (w,z,y,x), actual geometric slots are descending (x,y,z,w). E applies to last pair only, no mask on U10; S1 E=false.
- P5ZU1011OriginalCountIntegral.lean b417d4701707b1919219e387e450d6bf5a5e32aa, exists_S1_joint_count_le_saved consumes fixedJointIntegral + harmonicIntegral and actual native signed sums. fixedJointIntegral is ordinary (NOT H248-enhanced), see P5ZU1011SameRhoFixedCellPolyhedralIntegral be374c0effaa82f15b104e303d864950ff1375ba and V8. Cannot fill its hendpoint with V22. Do not delete old conditional theorem or change its meaning.
- P5ZU1011OriginalSixteenJointNearCapCompiler uses actualSmallRosserPlus in rowCoefficient. Its ordinary_native_binding/W_native_binding etc may serve ordinary anchor count, not H defect. P5ZU1011OriginalSixteenNearCapBoxProfiles fc82222ff5366acb27562951519cfe920950ffc8 nativeCost is only scalar enhanced 4(1-H)/r. Equality to actual physical coefficient density is false in general (V8). 
- P5ZU1011OriginalSixteenStateKernel.actualSwitched explicitly uses currentK, NOT K0. P5ZU1011OriginalSixteenFullHarmonic fd01d9523f6da70fd7210f3b8ee6e0d0e78a9cde full mean uses actualMinimum at currentK. Do not substitute it as equality to V22 K0 integral. For nonnegative omega, K<=K0 gives upper weakening, or parameterize switchedKernel at K0, preserve ordinary. Below we avoid minimum equality entirely and use chosen row upper bound.
- P5OriginalCoefficientArithmetic.lean 6836653337106815e5a2fe2bde6691d7689a136e savedU1011 and K0 exact.
- P5OriginalElevenEventualAssembly.lean d5639f38d8c3c55b4fce6138ce5a2a1671e10571 eventual_mean_of_joint_suppliers needs h1011: forall delta>0 eventually even, U10 + U11(E N) <= (b1011+2delta) H_N. Our stronger S1 delta bound is sufficient by positivity H_N, set E N=false, b1011=savedU1011. Other nine estimates not part of F086.
 
## 2. Actual count and chosen coarse-row majorant

Write count C_N(T) for sum over original positive joint labelled prime tuples in any region T of cardinal of actual quotient prime source, at original physical cutoff z. No artificial sigma weights; exact ordered labels, distinct old marks, original coprimality. By exact joint identity C_N(D)=U10+U11(false). Use canonical original n48 weak-index rows with half-open owner convention, last endpoint exact inclusion as source. Every tuple belongs to exactly one row; finite sum equality before taking limits. V21/22 choose one fixed tag for each row B before N, with directed lower saving q_B>=0. If q_B=0 may use uniform switched reference as the upper, even if no better branch; otherwise exact selected bound T_B^+ and reference lower R_B^- yield q_B/Q <= R_B-T_B (Q=2^80). If q_B=0 because computed saving negative, don't assert selected cost <= reference; use switched reference. Define analytic row majorant K_B(t):
 - tag0 or zero saving: switched actual K0 omega((1-S)/z)/z, with reference KC/z as optional bound;
 - selected tag p: 4(1-H_B)/(cap_p(t)-S) with H_B = min of frozen H248 over all closed cells meeting actual clamped ratio range of B, or stronger independently proved constant if same bound is retained. Use V21's exact H_B, not V19 witness as replacement.
All eligible row tests on full closed box; residual L_p>=w>=a, actual A=1 as V8, nonnegative H_B<=1. Strict vs tied row integration as V21; chosen ordinary tag need not minimize pointwise or at corner. For every row, integral of chosen count kernel <= R_B-q_B/Q by directed numeric bound, or reference if zero saving. No need calculate or equate fixedJointIntegral from old unenhanced receiver. Global row integral sum <= C0-sum q_B/Q <= savedU1011 by V1/V22. To avoid generating row files use pure deterministic enumeration, finite verified sum, row choice computed from rational candidates or supplied tag data checked for legality and bound. Numeric q_B not an analytic count statement.

## 3. New simplification: use ONE fixed upper anchor per ordinary n48 row

This eliminates need for table-wall strips or discontinuous physical H lookup in this specific terminal receiver. For each eligible ordinary B set s_B=max(2, max_{t in B} (cap_p(t)-S(t))/w(t)), exactly ratio at lo vector by V21 monotonicity. 2<=s_B<3 (V8 cardinality estimates; all closed endpoints in a..d). s_B is a rational fixed number before N, not a tuplewise variable. It lies in the same closed interval used for H_B, so H_B is a valid lower defect at fixed s_B from V19 uniform cell theorem; choose any containing cell with value>=H_B. No alteration of frozen H lookup at exact knot. A(s_B)=1. For clamped s_B=2 use actual certified cell50 (right side), H_B<=that value; if ordinary upper at exactly2 supplied via comparison from above, use s in (2,2+epsilon) inside cell50 and take limit, preserving H_B. No reliance on treating positive-volume clamp as null. For any microchart T subset of B choose fixed total level nu with all actual old gate tests <nu<inf_T cap_p. For each marked tuple with Bprod=N^S and w actual smallest log prime, R=Qlevel/Bprod=N^(nu-S), physical comparison cutoff R^(1/s_B) satisfies
 log_N cutoff=(nu-S)/s_B < (cap_p-S)/s_B <= w < z
by strict nu<cap and s_B>=ideal ratio. Hence original quotient count at z <= true literal count at comparison cutoff (lower cutoff means larger positive count). All physical cutoff and retained ceiling gates hold; branch retained, old full and selected residual tests have fixed strict margin. Actual alpha=(1-S)/(nu-S)>=2 since 2nu<=306/256<1+4a<=1+S. Do not reset alpha to2.
Apply actual upper defect theorem at FIXED s_B to the real marked family T:
 C_N(T) <= (1-H_B+epsilon_T)*Theta_{Qlevel}(T)
 eventually, or absolute o(H_N) on zero-mass chart. This is exactly the desired enhanced count and uses real W1/W2/BH action count graph, NOT a rewriting of Rosser density. The typed supplier must support fixed s and moving cutoff R^(1/s) for actual marked tuples at fixed total level (V13 chart transport); if only fixed cutoff theorem exists, derive this by fixed subchart lower cutoff comparisons and actual closed-cell defect uniform proof, with arbitrarily small reserve. At s_B near right endpoint, a smaller cutoff corresponds to greater argument; choose comparison within cell on left when possible, or use actual typed theorem at fixed s_B with physical cutoff buffered and approach s_B from within its certified interval. More directly, use original fixed-s_B count assertion of V19's real family invariant, whose cutoff is already actual R^(1/s_B). This assertion is still to be proved from V7/13, not silently assumed as existing Lean theorem. No variation of s_B across actual tuples.

For each fixed T, NM13 gives Theta/H_N -> 4 int_T 1/(nu-S) dmu. Therefore for arbitrary absolute reserve e_T>0 (bounded mass, no divide by zero),
 C_N(T)/H_N <= 4(1-H_B) int_T 1/(nu-S) dmu+e_T
 eventually even. If T has zero mass, same absolute statement requires genuine supplier bound; or assign switched on this T before applying ordinary. This proves integrated enhanced count, not ordinary nativeMean equality.

## 4. Finite refinement and total error, including tied bins and actual boundary tuples

All original B are finite closed rectangles with certified strict gate margin if ordinary tag, so for each such B let g_B>0 be min of affine gate slacks over B. To obtain small level loss, subdivide into fixed rational half-open microboxes side<=eta0, use disjoint ordered prime slot intervals where needed. Remove thin strips at ordering equality/box edges for actual arithmetic tuples (including real points on exact boundary); use switched for entire removed set rather than count them as zero merely because Lebesgue null. Proper affine strip reciprocal mass controlled by ActualPrimePolyhedralTestFunctions / AffinePrimeWallReserve; for each row a finite union of strips, weights bounded. Choose total strip mass <= e/(8*Msw), Msw=K0*C/a. For exact ordering disjoint interval condition in residual factor proof, exclude microboxes where adjacent coordinate ranges overlap. These are in |t_i-t_j|<=2eta0; finite proper walls, strip mass ->0. Remaining charts are disjoint, one original tag, all old gate margins stable. If using mixed-gate native generic families directly, no strip removal needed for box faces; keep explicit proof either way. Do not use H knot strips: fixed s_B handles all profile jumps. For each microchart T set nu = inf_T cap_p - lambda, fixed positive lambda sufficiently small that nu>sup_T gate_max and nu>=1/2. Existence by cap/gate affine Lipschitz and original strict margin (if T small enough); bound cap variation <=(3/2)*sum coordinate widths<=6 eta0. Let lambda<=eta0. Then for all t in T,
 0<cap_p(t)-nu <=7 eta0;
 L_p=cap_p-S, Lnu=nu-S>=w>=a (strict full last square).
 Thus
 0<=1/Lnu-1/L_p <=7 eta0/a^2.
 Since 0<=1-H_B<=1, ordinary integral error <=28 eta0/a^2 * mu(T).
 Whole domain mu(D)<=((d-a)/a)^4<16 (bound full cube by a^-4 volume).
 Sum ordinary level error <=448 eta0/a^2. Choose eta0<e*a^2/1792 to pay e/4, and below every finite strict gate allowance. Order strip mass and level mesh constraints can be simultaneously met since both go to zero at fixed graph. For each positive chart, choose e_T=e/(4*max(1,#charts)); for switched charts likewise. Actual all charts' thresholds finite max (including normalization and actual upstream estimates) once e, finite partition, seed/action proof graph fixed. No mesh moving with N, no uniformly in all possible grids theorem. This yields for arbitrary e>0:
 eventually even C_N(D)<= (sum_B int_B K_B dmu + e) H_N.
 Because numeric integral upper already <=savedU1011, no need consume tiny V22 slack to absorb errors: use e arbitrary as target delta. Can also allocate half of strict numeric margin if desired, but not needed. For δ>0 choose e=δ.

## 5. Positive switched count and unit correction

V20 and historical numerical prose wrote that S<1 means unit residual impossible. This is FALSE as a finite arithmetic assertion: r=1 can occur with Bprod<N, N-Bprod prime. Correct proof: on entire D, Bprod<=N^(d+3h)=N^(173/250), and distinct ordered prime tuples inject into Bprod by unique factorization. At most floor(N^(173/250)) such tuples, each unit contributes at most one prime. Since singularSeries bounded below by positive universal constant, ratio to H_N = O(N^(-77/250) log² N)->0. No unit cost in limiting integral, not zero finite count. Applies on every chosen subset and boundary strips without double-payment; use global unit count once. V22 numeric limit unchanged. Need same correction in final Lean receiver, not repeat source prose. For r>=2 use actual rough count upper uniformly for physical z=N^z, t=(1-S)/z in [77/38,3332/417] subset (2,8), actual X=N/Bprod and strict BP<N. Bound total unsifted mass on fixed labelled region by actual reciprocal measure and rough envelope; exact normalization of positive theorem U as V3/V5 (do not infer pointwise prime-complement upper for each B). Canonical sorted suffix primeFactorsList ensures fixed bounded rank <=11 and all primes>=N^a, fixed label graph. Use P5ZU1011OriginalFallbackPositive primeWord/rank_support/rank_product_sum finite algebra generalized to chosen fixed region; theorem currently specialized to fallbackTuples of uniform cube n, not direct n48 owner. Need parameterize finite carrier subset of jointSelector and same proof (not duplicate full U). For each fixed chosen microchart, source positive U finite labelled family at actual K_U<=K0 bounds count by (int_T K0 omega((1-S)/z)/z dmu+e_T)H_N. For removed strips use C>=omega and Msw bound. If positive U requires real analytic suppliers F023/F037 and F041/F043, record those as dependencies, not new hypotheses in exported theorem or assume general arbitrary upper weight. Do not route all high-support charts to no-medium Brun (V2 counterexample).

## 6. Exact terminal ABI and atomic implementation order

Proposed target (name chosen here, not existing Lean declaration):
theorem eventually_S1_enhanced_joint_le_saved :
  forall delta : R, 0 < delta -> eventually N in atTop, Even N ->
    currentChenUpsilon10 N + currentChenUpsilon11 N (fun _ => False)
      <= (P5OriginalCoefficientArithmetic.savedU1011 + delta) * singularNormalization N

Direct input list:
 TC01 actual original count identity and complete domain (existing theorem).
 TC02 exact n48 chosen row cover and checked V22 bound (numeric witness done; generic Lean certificate open).
 TC03 actual typed fixed-s closed-cell count theorem (V7/V19; real F041/F043, seed, actual ordinary + switched suppliers open).
 TC04 actual fixed positive product U at K<=K0 (V3; F023/F037 etc open).
 TC05 generic fixed affine reciprocal chart theorem + trueLi/Euler normalization, actual same-level Theta formula (V13).
 TC06 actual rough asymptotic uniform [2,8], positive C_N lower, original global omega cap (existing source declarations to bind).
 TC07 H_N>=0/positive eventually (existing).
No hendpoint with old fixedJointIntegral, no invented signedAP for enhanced density, no hLower/hUpper global claim. Terminal theorem after discharging true inputs, no theorem-with-unresolved-assumptions counted as acceptance.

Atomic nodes:
 T01 exact joint source and slot reversal -> C_N(D).
 T02 canonical half-open owner -> exact finite count sum.
 T03 verified row q_B and chosen branch -> real row integral upper (numeric semantic).
 T04 exact monotone L/w max -> fixed s_B.
 T05 containing closed-cell defect and A=1 -> H_B licensed at fixed s_B.
 T06 finite gate slack & refined width -> fixed nu legal and level loss <=7eta0.
 T07 original cutoff comparison -> actual count <= typed comparison count.
 T08 2nu<=1+S and old branch -> alpha>=2, stable ceiling.
 T09 T05/T07/T08 and real typed count -> enhanced count estimate, same-level Theta.
 T10 NM13 -> normalized actual integral, absolute error.
 T11 reciprocal difference bound -> global level-loss payment.
 T12 proper order/edge strips -> small harmonic mass; choose switched for actual boundary tuples.
 T13 finite unit tuple injection -> global power-small error.
 T14 actual literal cofactor, fixed rank labelled word -> U input, same original receiver.
 T15 actual rough count + positive U -> switched integral estimate incl strips.
 T16 finite threshold max and error allocations -> C_N(D)<= (row majorant sum+delta) H_N.
 T17 verified row reference/savings aggregate -> row majorant sum<=savedU1011.
 T18 exact original count, T16/17 -> eventually_S1_enhanced_joint_le_saved.
 T19 H_N nonnegative -> delta to 2delta weakening, existing eventual_mean_of_joint_suppliers h1011 at E=false.
 T20 audit imports actual theorem types, #print axioms, compiler/kernel receipts; no acceptance until closed.

T04–08, T11, T13, T16–19 mathematical derivations explicit. T01 source confirmed; T02/03 proof interfaces from V1/V21/22 need actual implementation. T09/T15 real upstream estimates OPEN, T10/T12 existing generic source binding needed, T17 directed verifier OPEN. This design avoids original native density receiver mismatch, currentK/K0 identity mismatch, and unnecessary H knot strips. Does not prove unresolved F041/F043 or F023/F037; no S2 mask expansion. Next prepare exact reusable Lean certificate verifier atomic interface (log, derivative, integral, directed row blocks, H248 causal proof) and audit actual seed and upstream theorem types. F086 DESIGN_OPEN, construction LOCKED. No new axiom/sorry/admit/native_decide/unsafe, no kernel receipt, no numeric replay.