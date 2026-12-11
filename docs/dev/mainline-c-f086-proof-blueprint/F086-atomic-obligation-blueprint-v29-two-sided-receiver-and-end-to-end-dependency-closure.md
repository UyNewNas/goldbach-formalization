# F086 V29 — two-sided fixed-anchor receiver and end-to-end dependency closure

Baseline V28 acc9d48bfb036ca75871fc78100f90aa04156643; retain V9–V28 source notes. DESIGN ONLY: no Lean source edits/builds, no numerical reruns. Frozen scope is F086 S1, E=false, original U10+U11 joint source, all 16 policies including W, complete negative domain, H248, n48, K0=67619/10000, B48=408427750921032759710349/2^79. No S2, no new formula, no changed endpoint. This revision resolves the exact direction contract for ordinary upper/lower fixed anchors and consolidates the only valid terminal dependency graph. It does not prove F041/F043/F023/F037 or claim F086 design frozen.

## 1. Exact terminal proposition and source identity

Target to prove, eventually for all sufficiently large even N:
  U10(N)+U11(N, empty) <= (B48 + epsilon) H_N,
  H_N=singularSeries(N)*N/(log N)^2,
  B48=408427750921032759710349/2^79.
The exact source identity is already present in CurrentChenUpsilon1011JointOverlapFiniteMean.lean:
  currentChenUpsilon10_add_11_eq_joint_source
(or its currentChenUpsilon1011_joint_upper consumer).
S1 E=false is essential: U10 has no pair mask; U11 receives the empty mask. Preserve ascending tuple owner (w,z,y,x) and descending geometric slots (x,y,z,w), and preserve the complete joint source partition. V23 pins this exact receiver; do not substitute the old unenhanced fixedJointIntegral, native sigma, or a currentK/K0 equality.

## 2. Critical correction: the ordinary receiver must be genuinely two-sided

Existing source audit:
- OrdinaryRosserFirstExitPolicy.lean (3e1d8b7d0b329ddb6f22876fcc328828702b885f) already proves exact coefficient dictionaries for BOTH signs:
  firstExitRetainedCoefficient_ordinaryParityRosser_eq_actualPlus
  firstExitRetainedCoefficient_ordinaryParityRosser_eq_actualMinus
  and polynomial identities. Lower requires the actual rough carrier primes to lie strictly below the residual level.
- FirstExitPresieveProjection.lean (7882597397f241daa195ea29e11e2f447c4a8b85) proves both directed presieve projections:
  oddFirstExitRetainedPolynomial_presieveProjection (upper)
  evenFirstExitRetainedPolynomial_presieveProjection (lower).
- ActualSmallRosser.lean (7694cfab8b78a5df4a927ed14878935d2b4855f1) supplies actual small lower/upper coefficients and actualSmallRosser_sandwich_nat.
- ActualSmallRosserDensity.lean (964f2774dc2900a6e6dda0d5f8f833ada2803d4a) supplies the two-sided beta density sandwich.
- ActualRosserLowerThreshold.lean (1cb34d8752403c82c378be9b1fb99824aa359d3c) supplies the genuine fixed-s lower threshold.
- SmallRoughDensityError.lean (1765ebb92497277a04c8a185b63b611821023f2d) supplies physicalDensitySum_smallRoughRho_error, including signed coefficients.

Current P5OriginalOrdinaryPresievedSigma.lean and P5OriginalOrdinaryPresievedQuotientUpper.lean are SOURCE_ONLY / UNCOMPILED and upper-only: ordinaryRetainOdd, rowSupport, rowCoefficient, presievedSigma, quotient_upper, original_row_upper, original_same_presieved_sigma_upper. There is no verified lower row receiver or quotient_lower in the inspected source. Do not claim V10's lower algebra has already closed the original count receiver.

### 2.1 Exact lower physical coefficient

For each fixed old-prefix chart and residual level R, let P_r be the finite rough prime carrier [w,z) with primes dividing N removed, and let c^-(d) be the exact lower coefficient
  firstExitRetainedCoefficient (ordinaryParityRosserPolicy true R) P_r d.
Use the exact lower dictionary above, not the upper ordinaryRetainOdd coefficient. Let P_s be the actual small carrier below w and betaMinus/betaPlus the one common small Rosser pair. Define the physical lower coefficient on the product support by
  rho^-(n) = -smallRoughRho(P_s.divisors, P_r.prod.divisors,
                             (fun d => -c^-(d)), betaMinus, betaPlus) n.
This sign is forced: for c>=0 use betaMinus, for c<0 use betaPlus, so the attached value is <= c*I_small. Together with the actual lower rough Rosser divisor inequality, the product is a pointwise lower minorant of the full coprimality indicator. It is NOT the negative of an upper Rosser coefficient. The existing unique small/rough factorization makes rho^- one physical coefficient with |rho^-|<=1.

Upper keeps the existing positive orientation with c^+ and signAttachedValue(c^+,betaMinus,betaPlus). The two signs have different physical coefficients and different finite supports; each sign separately must use exactly the same rho in its count, reciprocal-totient density, signed AP term and centre correction.

### 2.2 Exact count-cutoff direction, before taking limits

For a fixed original source row let z_src(t) be its literal roughness cutoff and let R(t) be its physical residual level. On each fixed compact chart T_k, choose two constant anchors z_k^- and z_k^+ BEFORE N, with
  z_k^- <= z_src(t) <= z_k^+ < smallest old marked prime
for every t in T_k. Then the source-set inclusions are
  S(z_k^+) subseteq S(z_src(t)) subseteq S(z_k^-).
Consequently:
- upper count: enlarge the source to z_k^- and apply the actual upper Rosser coefficient c^+;
- lower count: restrict the source to z_k^+ and apply the actual lower Rosser coefficient c^-.
Do not reuse the same cutoff on both sides unless equality is actually proved. The current Z<=t.1.2 in original_row_upper licenses only the upper direction; it does not prove a lower bound.

The fixed-anchor residual sieve arguments are s_k^-=log R/log z_k^- and s_k^+=log R/log z_k^+. Ensure z_k^+<=R for the lower Rosser theorem; when s_k^+<2 the lower ordinary multiplier is zero and the lower count statement is only nonnegativity. For s_k^+>=2, the fixed positive margin gives z_k^+<=sqrt(R) and all first-exit/Dwell gates. At s=2 preserve strict prime cutoff p<z<=sqrt(R); never delete a structural clamp. For every chart, pay |s_k^pm-s(t)| by the actual continuity modulus of A,a and the frozen closed-cell minimum of H,h. At knots use the actual min lookup; constant-on-a-chart knot regions remain intact. Proper walls are paid by V28/V13. This is the noncircular fixed-anchor realization of V26.

### 2.3 Required lower receiver atoms (new work, no theorem claimed)

Build a lower companion to P5OriginalOrdinaryPresievedSigma:
1. lowerRowSupport: divisor support of the exact rough carrier for the fixed lower anchor z_k^+.
2. lowerRowCoefficient: sign-reversed smallRoughRho above, with ordinary lower rough coefficient.
3. lowerMarks, lowerPhysicalSupport, lowerSigma: preserve the same original Four tuple, fullPrefix, selected policy, occurrence multiplicity and exact product pushforward as the upper receiver.
4. lower_row_lower: apply the pointwise small and rough Rosser lower sandwiches to each actual prime output, sum only nonnegative prime indicators, and derive original row count >= lower weighted AP row. Keep the centre/excluded-prime term explicit; do not assume it vanishes.
5. lower_exact_pushforward: same physical rho in density, signed AP, centre. This is the lower analogue of exact_pushforward.
6. lower_same_presieved_sigma: prove the directed lower beta density using evenFirstExitRetainedPolynomial_presieveProjection and physicalDensitySum_smallRoughRho_error with c=-c^-; negate the error inequality in the correct direction.
7. lower_signed_AP: invoke F043 on the actual lower atom family, with the same coefficient and exact coprime correction F044.
8. lower_row_main: combine lower count, lower density, signed PP, centre payment and fixed-anchor limit.
No use of a lower coefficient as an input to a positive switched U theorem. This is the main remaining F086-local receiver gap.

## 3. Atomization and actual F043 caller

V11's rounded first-exit compiler is the selected route, not a claim that an arbitrary sharp wall is PP-admissible:
- choose the common log-prime alphabet and mesh tau after all physical/analytic margins and before N;
- test only the permitted Rosser exit parity at the rational upper endpoints of each interval;
- retain the original parity sign and exact lower/upper coefficient;
- use endpoint monotonicity to prove the rounded accepted support lies in the actual D^well envelope, with rank bounded by J;
- exact word ownership, unique sorted prime factorization and the original repeated-label factorial give a finite sum of labelled interval convolutions;
- partition each atom into three one-bounded factors with the exact restoring scalar; attach beta to the third factor using unique small/rough factorization;
- preserve global squarefreeness until the weighted collision payment;
- use V12's common endpoint-capacity algorithm for all 15 selected masks and the distinct W overflow/continuation path; prove all four M inequalities on each WHOLE atom box, not per tuple.
The mesh-rounded coefficient remains a genuine pointwise sieve weight. The difference from the exact unrounded coefficient is paid as a relative density error O_J(tau) using the fixed affine-strip reciprocal-prime theorem and V_r>c_r>0. Do not assert an O(N/log^A N) signed error for the missing sharp wall.

For each fixed finite word/atom, construct its actual W(N,i,tuple) as the product of the original labelled interval indicators and fixed smooth/partial-summation factors allowed by the source. The finite index i includes policy, old chart, residual word, selected/W branch, and HB atom; it is fixed independently of N. One common threshold is the maximum over this finite family. The actual PP call is:
  Part3.UniformPrimeProductTarget (ι := AtomIndex) k cap Q rho W.
It must use the same physical Q and rho as the count and density. Rank, positive prime floor, W<=1 and product<N are NOT by themselves geometric licensing.

F041/F043 contracts are exactly those in Part3DistributionTargets.lean:
- F041: RestrictedMediumObligation F B C0 sigma kappa c0, with every actual MediumAdmissible gate and UniformAuxiliarySW. Part3E1CompletedAggregate is only partial E1 and is not this theorem.
- F043: UniformPrimeProductTarget for the actual finite atom family, including true geometric compiler, HB alternatives, auxiliary SW, exact coprime mean and all whole-box M gates.
- F044: exact coprime-source correction. PhysicalUpperWeightBridge.lean defines physicalCoprimeCorrection as the exact difference between the modulus-dependent coprime source mass and the total source cardinality, divided by phi(q), summed with the SAME rho. Its theorem sum_rho_mul_halfProductCongruenceMass_eq decomposes the source AP sum into total mass times physicalDensitySum + physicalCoprimeCorrection + physicalDistributionError. F086 must instantiate the corresponding rank-k original marked-product identity and pay its correction explicitly; the Part3 target's coprime mean 1_{(labelledProduct,q)=1}/phi(q) must remain intact. P4BLabelledPairDictionary.primeProductSignedError_eq_realPhysicalDistributionError is a proved exact rank-two dictionary with the same Q and rho, not a distribution estimate. The omega_N(q)/phi(q) term from V9 applies only to its separate rank-one prime-AP reduction and must not be substituted for general F044.
The source P4BDirectPPUpperAssembly.lean is explicitly conditional on F043 and a same-rho density input; it is not a proof of F043. The signed ordinary receiver and positive switched receiver are distinct families and cannot share a coefficient by name alone.

## 4. Positive switched U and boundary strips remain separate

- V27 exact receiver: eventually_marked_products_le_compact_upper in P5U6ManuscriptSwitchedPositive.lean (85c44c224e9100c4141e9c8a30a876e87d21ebd9) reduces the actual positive count to physical density + signed PP + epsilon. It does not prove signed PP.
- F023 supplies the actual Full87/positive upper count licence; F037 supplies the actual same-rho density bound. Both remain unclosed. Keep the exact original K0 and switched costs for sharp rows.
- V28 classical two-form Selberg upper sieve is only for boundary strips. Bind C_* exactly to twinPrimeConstant in SingularSeries.lean (twinPrimeConstant_pos, twinPrimeConstant_le_singularSeries); no extra leading factor 2. Its finite Selberg algebra gives X/G+R^6 and strip mass O(width), subject to positive residual/cutoff floors and V13 reciprocal-prime limits. It removes F041/F043 from those coarse boundary payments only; it does not replace K0, H248, n48, F023/F037, or sharp W1/W2 counts.

## 5. Local integration and terminal numerical chain

Reuse, without changing arrays or constants:
- V13: generic finite-rank affine-polyhedral reciprocal-prime limit, fixed chart mass and same-level normalization Theta/H_N -> 4 integral W/L; trueLi and Euler normalization; proper-strip payment; structural knot preservation.
- V25: independent Seed numeric witness. Q80 base lower 24588771629705095149989/2^80 > 20249/10^6; first feedback lower 157652488810875560857620/2^80 > 13/100; four exact updates give J4=23273777353/10^12 > 2327/100000. These are numeric witnesses, not Lean/kernel receipts or actual count licences.
- V19: independent 24-round old-only H248/h248 witness dominates all 400 frozen targets; 350 nonzero entries, 50 lower zero entries. Minimum nonzero slacks: H 177123102387744086/Q80, h 177228209914099360/Q80. It is not a historical producer replay. It requires actual Seed, fixed-anchor count soundness and action bank licences.
- V22: independent directed n48 aggregate covers 249900 low + 940800 high rows = 1,190,700 rows, with ties retained. Total 80143857538823036637356/Q80 exceeds frozen S48=80143842587956428621808/Q80 by 14950866608015548/Q80. Candidate upper 816855486891198911405150/Q80 is below frozen B48=816855501842065519420698/Q80. This is a numerical witness, not a kernel proof of row semantics.
- V24: generic rational interval, log, Simpson/trapezoid, action-row, closed-cell recurrence and streaming n48 checker ABI. Reuse exact primitives; do not substitute old RationalLogCertificate.check_sound for the tighter stored remainder without proving the matching inequality.
- V23: exact S1 count receiver and terminal assembly. Its fixed-s H248 count invariant must be actual and closed-cell uniform; the old unenhanced fixedJointIntegral is not a valid endpoint input.

## 6. Exact dependency DAG and freeze criteria

| Node | Owns | Required output | Current truth |
|---|---|---|---|
| F023 | real Full87 positive upper | actual positive count majorant | OPEN |
| F037 | same-rho positive density | actual density <=(K1+o(1)) C_N/log N | OPEN |
| F041 | restricted medium | RestrictedMediumTarget | partial E1 only |
| F043 | HB/Brun/medium signed PP | UniformPrimeProductTarget for actual atoms | unproved target |
| F044 | coprime mean | exact prime AP correction | conditional consumer |
| F086-R+ | positive switched receiver | same-rho upper count | source-only receiver; needs F023/F037/F043 |
| F086-R- | ordinary lower receiver | same-rho lower count/main/AP | not yet implemented |
| F086-STRIP | coarse boundary | O(width) normalized count | V28 mathematical derivation; source binding pending |
| F086-CHART | fixed/variable chart integration | exact normalized action integrals | V13 source theorem binding pending |
| F086-SEED | initial actual count seed | closed-cell seed invariant | numeric witness only |
| F086-H248 | 24-round causal recurrence | actual ClosedSound for all 400 cells | numeric witness only |
| F086-n48 | row semantic verifier | exact aggregate <=B48 | numeric witness only |
| F086-TERM | original S1 terminal | eventual U10+U11 <=(B48+epsilon)H_N | conditional design |

Design freeze requires, in order:
1. write and prove the lower physical coefficient/count/density/AP receiver (Section 2.3);
2. bind V11/V12 atom words and selected/W capacity proofs to exact MediumAdmissible and UniformPrimeProductTarget callers;
3. close shared F023/F037/F041/F043/F044 in their own shared tracks, without adding them as axioms or silently treating target Props as theorems;
4. bind V28 strip, V13 chart and same-level normalization to exact declarations;
5. prove V25 seed and V19 closed-cell ClosedSound using actual count suppliers;
6. implement V24 checker and verify every used H248 stage/action and n48 row/chunk by kernel proof;
7. discharge V23 terminal with no unresolved assumptions, audit #print axioms, imports, build and independent kernel receipt.

Until all seven pass, F086 remains DESIGN_OPEN and Lean construction remains LOCKED. No new axiom/sorry/admit/native_decide/unsafe; no numerical rerun; no change to original target or formula lock.
