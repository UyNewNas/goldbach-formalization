# F041/F043 atomic design round 3 — DESIGN ONLY
Baseline de8b81eee6fdfc56037a60a4e48f0a4643746e60. Preserve original formulas, all previous records, S1 b=3/4 and S2. User explicitly requires complete mathematical design BEFORE any formal implementation. No Lean source edits, compile submissions, or proof construction. No construction permission.

## 1. Correct the design budget: already accepted internal proofs are excluded
Historical README records continuous_packet_pointwise and regularPacket_of_discrete (2026-12-08, 4 targets strict/kernel); regularPacket_of_maass (2/2 kernel, source/object exact), holomorphic_packet_integral_le (2/2 strict/kernel), holomorphic_trace_sum (2/2 strict/kernel), original trace convergence (two targets strict/kernel), original Maass Fourier global (strict/kernel). Reuse their exact scoped conclusions; do not count new proofs for finite Cauchy, Parseval, diagonal, integration/aggregation. Conditional proof terms do not supply raw classical hypotheses.

## 2. Exact root and actual F041 input ledger
RestrictedMediumObligation -> RestrictedMediumTarget (ImbalancedChen/Part3DistributionTargets.lean). Actual source candidate SameFamilyOldspaceRootCandidate.lean still has 58 parameter blocks, 23 raw premise blocks. Each raw binder below is copied from the original exact-input ledger; not a fresh claim of independent mathematical obligations or fully atomic implementation. All 23 remain actual binding candidates, not added external axioms. The eight external source applications are already documented. Use exact same spectral family; do not prove registered classical theorem bodies anew. If supplier cannot be found or represented, record FORMAL_BOUNDARY, do not declare an unconditional Lean proof. hComplete, actual eigenbasis and oldspace existence among the 58 parameter blocks are separate from these 23 raw premises. Source-level trace and sieve convergence are already paid conditional on S05/S08. The following is a complete enumeration of the 23 raw premise blocks in THIS candidate, not proof that all global inputs are supplied.
### I41-R01 — S03 — PROVIDER_MISSING
Supplier boundary: ABL oldspace orthogonality on canonical Forms
```lean
(_hOrth : ∀ z j, Orthonormal ℂ
      (fun p : Σ a, ιH z j a => (e z j p.1 p.2 : Forms z.val (j + 1))))
```

### I41-R02 — S03 — PROVIDER_MISSING
Supplier boundary: ABL oldspace completeness on canonical Forms
```lean
(_hSpan : ∀ z j, Submodule.span ℂ
      (Set.range (fun p : Σ a, ιH z j a =>
        (e z j p.1 p.2 : Forms z.val (j + 1)))) = ⊤)
```

### I41-R03 — S03 — PROVIDER_MISSING
Supplier boundary: ABL level-z dilation normalization
```lean
(_hf : ∀ z j a d, ‖f z j a d‖ = 1)
```

### I41-R04 — S03 — PROVIDER_MISSING
Supplier boundary: ABL (3.3) actual expansion
```lean
(_hExpand : ∀ z j a i, e z j a i = ∑ d, ξ z j a i d • f z j a d)
```

### I41-R05 — S03 — PROVIDER_MISSING
Supplier boundary: ABL (3.3), delta>0; coefficient exponent and uniform constant fixed before z
```lean
(_hCoeff : ∀ z j a i d, ‖ξ z j a i d‖ ≤
      (Xi0 : ℝ) * (z.val : ℝ) ^ (δ / 4))
```

### I41-R06 — S03 — PROVIDER_MISSING
Supplier boundary: newform oldspace divisor indexing
```lean
(_hCardBasis : ∀ z j a, Fintype.card (ιH z j a) ≤ z.val.divisors.card)
```

### I41-R07 — S03 — PROVIDER_MISSING
Supplier boundary: newform dilation divisor indexing
```lean
(_hCardDilations : ∀ z j a, Fintype.card (τH z j a) ≤ z.val.divisors.card)
```

### I41-R08 — S03 — PROVIDER_MISSING
Supplier boundary: registered ABL holomorphic Hecke bound on actual forms
```lean
(_hLam : ∀ (z : ℕ+) (A : ℕ), 0 < A → A.Coprime z.val →
      ∀ j a d, ‖lam z A j a d‖ ≤ (A.divisors.card : ℝ))
```

### I41-R09 — S03 — PROVIDER_MISSING
Supplier boundary: ABL lemma 3.1 actual canonical Forms signed positive frequency
```lean
(_hABL : ∀ (z : ℕ+) (A : ℕ), 0 < A → A.Coprime z.val →
      ∀ j a d (n : ℕ), 0 < n → n.Coprime A →
      sieveCoeff z.val (NeZero.pos z.val) (j + 1)
          (f z j a d : Forms z.val (j + 1)) cuspOneMatrix (A * n) =
        lam z A j a d * P3Period64NativeReconstructionSourceOnly.e
          (((A : ℝ) - 1) * n / z.val) *
          sieveCoeff z.val (NeZero.pos z.val) (j + 1)
            (f z j a d : Forms z.val (j + 1)) cuspOneMatrix n)
```

### I41-R10 — S08 — PROVIDER_MISSING
Supplier boundary: Pascadi D/Drappeau ordinary test envelope on same actual rows
```lean
(_hD : ∀ (z : ℕ+) (opp : Bool) (l : D4 → ℤ) {Y : ℝ}, 0 < Y →
      ∀ v : Index z (M z) (HolomorphicIndex z.val),
      ‖multiplier (t z) (holomorphicWeight z.val) opp l Y v‖ ≤
        (CD * testWeight 4 (l 0)) *
          ordinaryDrappeauEnvelope Y |regularHeight (t z) (holomorphicWeight z.val) v|)
```

### I41-R11 — S08 — PROVIDER_MISSING
Supplier boundary: Pascadi D high tail for Y<1/64 on same actual rows
```lean
(_hB : ∀ (z : ℕ+) (opp : Bool) (l : D4 → ℤ) {Y : ℝ}, 0 < Y → Y < 1/64 →
      ∀ v : Index z (M z) (HolomorphicIndex z.val),
      1 ≤ |regularHeight (t z) (holomorphicWeight z.val) v| →
      ‖multiplier (t z) (holomorphicWeight z.val) opp l Y v‖ ≤
        (CB * testWeight 4 (l 0)) *
          (1 / (|regularHeight (t z) (holomorphicWeight z.val) v| ^ 2 *
            Real.sqrt |regularHeight (t z) (holomorphicWeight z.val) v|) +
            Y / |regularHeight (t z) (holomorphicWeight z.val) v| ^ 3))
```

### I41-R12 — S05 — PROVIDER_MISSING
Supplier boundary: Drappeau 4.7/Pascadi H; same regular/exceptional partition, both cusps and signs
```lean
(_hRawMaass : ∀ (z : ℕ+) (one : Bool) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (K L : ℝ), 1 ≤ K → 1 / 2 ≤ L → ∀ a : ℕ → ℂ,
        classicalMaassEnergy (t z) (RM z) (lambda z) (RE z) one s K L a ≤
          ENNReal.ofReal ((CSieve : ℝ) * (K ^ 2 + L ^ (1 + δ) / (z.val : ℝ)) *
            ∑ n ∈ classicalSieveInterval L, ‖a n‖ ^ 2))
```

### I41-R13 — S05 — PROVIDER_MISSING
Supplier boundary: Drappeau 4.7/Pascadi H; exact canonical Forms normalization
```lean
(_hRawHolomorphic : ∀ (z : ℕ+) (one : Bool) (K L : ℝ),
      1 ≤ K → 1 / 2 ≤ L → ∀ a : ℕ → ℂ,
        classicalHolomorphicEnergy z one K L a ≤
          ENNReal.ofReal ((CSieve : ℝ) * (K ^ 2 + L ^ (1 + δ) / (z.val : ℝ)) *
            ∑ n ∈ classicalSieveInterval L, ‖a n‖ ^ 2))
```

### I41-R14 — S05 — PROVIDER_MISSING
Supplier boundary: Drappeau 4.7/Pascadi H; complete actual cusp family, native/printed normalization
```lean
(_hRawContinuous : ∀ (z : ℕ+) (one : Bool) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ (K L : ℝ), 1 ≤ K → 1 / 2 ≤ L → ∀ a : ℕ → ℂ,
        classicalContinuousEnergy z one s K L a ≤
          ENNReal.ofReal ((CSieve : ℝ) * (K ^ 2 + L ^ (1 + δ) / (z.val : ℝ)) *
            ∑ n ∈ classicalSieveInterval L, ‖a n‖ ^ 2))
```

### I41-R15 — S03/S04 — PROVIDER_MISSING
Supplier boundary: ABL (3.3) uniform XiM with eps=1/8, theta=7/64
```lean
(_obCoeff : ∀ z a i d, ‖obXi z a i d‖ ≤ (XiM : ℝ))
```

### I41-R16 — S03/S04 — PROVIDER_MISSING
Supplier boundary: ABL divisor indexed oldspace basis
```lean
(_obCardBasis : ∀ z a, Fintype.card (OI z a) ≤ z.val.divisors.card)
```

### I41-R17 — S03/S04 — PROVIDER_MISSING
Supplier boundary: ABL divisor indexed dilations
```lean
(_obCardDilation : ∀ z a, Fintype.card (OD z a) ≤ z.val.divisors.card)
```

### I41-R18 — S03/S04 — PROVIDER_MISSING
Supplier boundary: ABL/Kim–Sarnak Hecke bound on same dilation
```lean
(_obLamBound : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 → ∀ A : ℕ,
      0 < A → A.Coprime z.val →
      ∀ a d, ‖obLam z s A a d‖ ≤ (A.divisors.card : ℝ) * (A : ℝ) ^ (7/64 : ℝ))
```

### I41-R19 — S03/S04 — PROVIDER_MISSING
Supplier boundary: ABL 3.1 with K=1 and signed natural n, fixed exact quotient row
```lean
(_obABL : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 → ∀ A : ℕ,
      0 < A → A.Coprime z.val → ∀ a d (n : ℕ), 0 < n → n.Coprime A →
      RD z true ⟨a,d⟩ (s * (A : ℤ) * (n : ℤ)) =
        obLam z s A a d * P3Period64NativeReconstructionSourceOnly.e
          ((s : ℝ) * ((A : ℝ)-1) * n / z.val) * RD z true ⟨a,d⟩ (s * (n : ℤ)))
```

### I41-R20 — S02 — PROVIDER_MISSING
Supplier boundary: Kim–Sarnak Appendix 2 Proposition 2, same actual exceptional labels
```lean
(_hGapLower : ∀ z (v : E z), (975 : ℝ) / 4096 ≤ lambda z v)
```

### I41-R21 — S06 — PROVIDER_MISSING
Supplier boundary: Pascadi A, X=max(1,z/L), same level and signed DI row
```lean
(_hExceptionalFixed : ∀ (z : ℕ+) (s : ℤ), s = 1 ∨ s = -1 →
      ∀ L : ℝ, 1 / 2 ≤ L → ∀ a : ℕ → ℂ,
      (∑ v : E z, (max 1 ((z.val : ℝ) / L)) ^ tau (lambda z v) *
        ‖∑ n ∈ classicalSieveInterval L, a n * RE z true v (s * (n : ℤ))‖ ^ 2) ≤
      (CA * ((z.val : ℝ) * L) ^ δ) * (1 + L / (z.val : ℝ)) *
        ∑ n ∈ classicalSieveInterval L, ‖a n‖ ^ 2)
```

### I41-R22 — S07 — PROVIDER_MISSING
Supplier boundary: Pascadi J, X=threshold N Q, same full interval and phase
```lean
(_hExceptionalAverage : ∀ (N Q ω : ℝ), 1/2 ≤ N → 1/2 ≤ Q →
      (∑ z ∈ classicalExceptionalLevels Q, ∑ v : E z,
        (threshold N Q) ^ tau (lambda z v) *
        ‖∑ n ∈ classicalSieveInterval N, phaseAt ω n * RE z false v (n : ℤ)‖ ^ 2)
        ≤ (CJ * (Q*N)^δ)*N*(N+Q))
```

### I41-R23 — S01 — PROVIDER_MISSING
Supplier boundary: Drappeau 4.3/4.5, Pascadi E; both marks and same whole spectral family
```lean
(_hTraceEq : ∀ (z : ℕ+),
      ∀ (l : D4 → ℤ) {Y₀ : ℝ}, 0 < Y₀ →
      ∀ (m : ℤ), m ≠ 0 → ∀ (n : ℕ), 0 < n →
      letI : NeZero z.val := ⟨z.property.ne'⟩
      let G := regularAtom (z := z) (t z) (holomorphicWeight z.val) (RM z) (holomorphicRow z.val)
        (decide (m < 0)) l Y₀ m n
      geometry z l Y₀ m n =
        (∑' v : M z,
          ((1 / Real.cosh (Real.pi * t z v) : ℝ) : ℂ) * G (.inl v)) +
        (if 0 < m then OriginalHolomorphicWeightSum20261112.holSpectrum z.val n m.natAbs
          (P3Period64NativeReconstructionSourceOnly.spectralTest l Y₀) else 0) +
        ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          (∑ b : Parameters z, ∫ s, nativeContinuous b l Y₀ m n s) +
        (∑ v : E z, exceptionalMultiplier l Y₀ m (lambda z v) *
          RE z true v m * conj (RE z false v (n : ℤ))))
```

## 3. F043 consumer census — exact scoped rows vs unverified seeds
Frozen manuscript argument.tex lines 117–119 includes actual upper, lower, marked, ordinary descendants, positive switched. Exact root UniformPrimeProductTarget fixes k,cap,Q,rho,W before forall A>0 exists C>0,N0 forall even N>=N0 forall i. Same rho on congruence and exact coprime mean. Neither fixed P=17 upper nor rank-1 joint transport proves general root.

### CENSUS-01 — upper Full87 occupied actual row
- source: evidence/f043_deep_mobius_20261209/FULL_PROJECTION_UPPER_ACCEPTANCE_20261210.md
- consumer: checked_original_upper_from_full_projection_tail
- rank: actual HB row, original fixed rank at upstream
- Q: literal support / owner complement, C=max(D,R), cap floor N^.6 on nonzero rho
- rho: P1Full87ActualTaggedCoefficient.rho, original keep/tag
- W: original owner atom, modeScalar
- quantifier: P=17, delta,widthMax -> width,CA -> eventual even N -> all excluded rows
- status: accepted conditional consumer, signed tail missing

### CENSUS-02 — joint U10+U11 singleton high AP
- source: ImbalancedChen/P3BActualJointSingleton.lean
- blob: 97701e1fe590ace1b45e8554e59506b5e549453b
- consumer: eventually_original_joint_upper_with_smoothSingleton
- rank: 1
- cap: N
- Q: (jointSupport n N eta w E).filter (fun q => panModulusCutoff N L < q)
- rho: jointPresievedSigma n N eta w B E
- W: jointSingletonSmoothWeight 3 N kappa
- quantifier: reserve>0,kappa>0; exists L>=0; eventual even N; forall n,eta>0,nu,eps>0,eps<epsilonBudget,E
- status: source exists; exact same PP residual remains; no root acceptance claimed

### CENSUS-03 — joint high AP to singleton transport
- source: ImbalancedChen/P3BActualJointSingleton.lean
- consumer: eventually_joint_highAP_sub_smoothSingleton_logAccuracy
- rank: 1
- cap: N
- Q: jointSupport filtered cutoff<q (arbitrary cutoff)
- rho: jointPresievedSigma
- W: jointSingletonSmoothWeight A N kappa
- quantifier: A:Nat,kappa>0; exists C>0 before N and all n,eta,nu,eps,E,cutoff
- status: source transport only; not bound for signed PP itself

### CENSUS-04 — joint centre and below-half
- source: ImbalancedChen/P3BActualJointBelowHalf.lean
- blob: 31be44d1ff1a159ac38b2306beba44e1bc61b71a
- consumer: eventually_original_joint_upper_centre_and_belowHalf_paid
- Q: jointSupport, low q<=panModulusCutoff N L paid, high retained
- rho: jointPresievedSigma
- W: original prime AP
- quantifier: reserve>0; exists L>=0 before eventual N, n,eta,nu,eps,E
- status: historical compile/kernel receipt; high remains

### CENSUS-05 — all16 small trim
- source: ImbalancedChen/P3BAll16PrimeProductSmallTrim.lean
- consumer: eventually_original_all16_small_trim_log_saving
- rank: fixed k:Nat
- cap: P
- Q: jointSupport n N eta w E
- rho: jointPresievedSigma n N eta w L E
- W: W and W*chi(labelledProduct/N^(1-kappa))
- quantifier: fixed k,A,D,kappa>0,M>=0 before eventual N; W bounded M log^D; 0<=chi<=1,chi=1 on x>=2
- status: only trim difference; not full PP or proof of all16 coverage

### CENSUS-06 — P1 actual signed smooth singleton
- consumer: eventually_actual_p1_signed_smooth_singleton_PP
- status: prior ledger seed only; exact file/quantifiers not located this round; cannot merge with CENSUS-02

### CENSUS-07 — P1 actual signed smooth paired/marked
- consumer: eventually_actual_p1_signed_smooth_paired_PP
- status: prior ledger seed only; exact Q,rho,W,rank,mask and source not located

### CENSUS-08 — actual lower trees
- status: FRONTIER; concrete consumer census incomplete

### CENSUS-09 — marked queries and ordinary descendants
- status: FRONTIER; concrete consumer census incomplete

### CENSUS-10 — positive switched/unpaired U10/U11
- status: FRONTIER; cannot infer from joint upper
GitHub code search returned no results for exact symbols (default branch only); compare short...baseline returned capped 300 changed files for 876 commits, not exhaustive. Several guessed module filenames returned 404, including paired and retained-moving singleton/paired. Do not infer no file exists. Need full pinned tree and actual declaration type/value edges, then confirm every manuscript admitted family instance. No full census claim.

## 4. General arithmetic feasibility design for the EXISTING three-slot smoothing proof
Original exact row: selected Mobius m, complementary one/log n,v plus unit, same occupied/first gate; original owner rectangles common to m,q, original Brun/Abel constituents q independent, |a(m)|,|f(n)|<=1. Physical mask arbitrary subset of target-coprime q<=N^theta_hi with norm rho<=1, same primitive mean. MXY=O(N) from actual occupied support, not relaxed scale box. Fix rational uniform box s_-<=log_N M<=s_+, x_-<=log_N X<=x_+, positive Y with polynomial upper bound, actual c=N^o(1) positive. All subpower bounds uniform. Choose fixed rational theta_lo,theta_hi,h,k with 0<theta_lo<=theta_hi<=.6, h>0,k>0,k<theta_lo, and original two-long/Brun/rough/owner hypotheses. No new root hypotheses; these are a sufficient route only on actual rows where proved. H=floor N^h and frequency split N^k.

D3-S01 input s_+,theta_lo -> low q exponent e_low=s_++3 theta_lo/2 via existing OWNER_TWO_LONG_BAND_PAYMENT (actual two free slots and frozen short mass).
D3-S02 input s_+,x_+,h -> e_boundary=s_++x_++h via exact convolution boundary count, divisor subpower and separate x=N payment N^(theta_hi+o(1)).
D3-S03 input s_+,x_+ -> e_zero=s_++x_+ via primitive mean inclusion-exclusion and divisor harmonic.
D3-S04 input s_+,x_+ -> modulus lcm exponent l=s_++2x_+.
D3-S05 input k,theta_lo,s_-,x_- -> variation exponent v=max(0,1+k-theta_lo-s_--x_-).
D3-S06 input x_+,l -> offdiag completion exponent 2x_++l/2.
D3-S07 input theta_hi,x_+ -> zero-GCD and diagonal exponent theta_hi+x_+.
D3-S08 input S05–S07 -> second moment exponent e2=v+max(theta_hi+x_+,2x_++l/2).
D3-S09 input S08,theta_hi,s_+ -> e_mid=s_++(theta_hi+e2)/2 from Cauchy and dyadic frequency weight.
D3-S10 input s_+,x_+,theta_hi,h,k -> e_high=s_++x_++2theta_hi-h-k.
D3-S11 input S01–S03,S09,S10 and fixed gap eta>0 with all these exponents<=1-eta, theta_hi<1, actual uniform subpower and arbitrary-log Brun/owner strip budgets -> source-level arbitrary fixed log-saving on this exact row box. Proof choose uniform subpower slack eta/2, power vs logs, finite sum of branches. Keep all original masks, mean and geometry. No arbitrary choice of parameters after N; a finite covering must give fixed positive margins. These algebraic formulas are obtained by keeping exponents symbolic in the EXISTING PHYSICAL_BOX_SMOOTHING_ALL_MODULI_ROW_PAYMENT_20261210.md proof; not independently verified full general theorem. In particular extension to other slot patterns is not authorized by these expressions.

Exact example: s_- .119,s_+ .121,x_- .319,x_+ .321,theta_lo .58,theta_hi .6,h .54,k .12: e_low .991; e_boundary .982; e_zero .442; l .763; v .102; e2 1.1255; e_mid .98375; e_high .982. Strict common margin .009. This is original documented box, not fresh coverage.

## 5. Correct T4 gap and stop conditions
Earlier REMAINING_DENSE_RAW_QVDC_REDUCTION_20261210.md used actual .12/.32/.56 row and nonclustered high modulus witness. Later PHYSICAL_BOX_SMOOTHING_ALL_MODULI_ROW_PAYMENT_20261210.md pays that SAME exact slot/scale family across the full original cap on paper using ordinary Weil. Thus that witness cannot establish nonempty T4 after the whole-row branch (conditional on completion and exact applicability of this smoothing proof). Do not require twisted rational Weil for that witness. Old .101/.339/.56 witness is paid on band q<=N^.5978, not whole-row generality. Neither establishes all remaining T4 nonempty nor empty. qVDC nonzero-frequency correlation is an optional stopped route: no new external input. Keep it out of mandatory DAG. General T4 = exact complement of prior proven predicates in original support on other rows. Required estimate at fixed upper accuracy is the literal JOINT modeScalar*sum_owner E_owner(T4) = O(N/log^17 N), with width and constants chosen before N. An ownerwise absolute bound at 19 is sufficient but NOT necessary; do not force stronger obligation if original joint signed cancellation is needed. For full F043 all-A and all actual family instances still required. No mathematical proof of T4 or full family exhaustion available.

## 6. Final design gate
A blueprint is complete only with all true ancestors resolved either as scoped accepted providers, approved external source applications with exact actual premises and proof boundary, or fully specified unproved-in-Lean mathematical derivations with all inputs and no unresolved new lemma. Distinguish conditional Lean closure from complete unconditional kernel closure. Unknown analytic estimates are MATH_GAP, not atomic construction tasks. Unknown consumer universe is FRONTIER, not empty. No final frozen atom count. Construction_ready=false globally until both F041 and F043 designs pass, as user requested. No actual mathematical gap closed or new Lean acceptance this round. Source-only design archive.
