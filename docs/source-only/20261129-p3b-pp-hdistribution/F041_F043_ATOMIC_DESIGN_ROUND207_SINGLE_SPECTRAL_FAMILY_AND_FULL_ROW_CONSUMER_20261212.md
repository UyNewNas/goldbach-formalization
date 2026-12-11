# R207 — single-family spectral source bridge and F043 exact-consumer census

Baseline 9b54850e6e9137c46dd6f4ee90cb1525cdc66682 (R206); branch compare identical. DESIGN / SOURCE-APPLICATION AUDIT ONLY. Frozen 1106 F041/F043 and S2 unchanged; S1 b=3/4 remains the active calibration. Re-read F041_F043_ATOMIC_PROOF_BLUEPRINT_20261210.json, SameFamilyOldspaceRootCandidate.lean and its diagnostic, F041 actual W2 budget audit, F041 offdiagonal priority/binding audit, P3BActualMediumFamily, P3BActualTaggedRegularMedium/UnitSlots/GroupTensor, F043 direct projection, and full physical-box smoothing handoff. No new external theorem, axiom, Lean production edit, compile or acceptance. This round stops the R192–R206 localization loop and reconnects both formulas to the registered original sources and consumers.

## 0. R206 terminal audit

R206's center-folding identity and physical Fourier dual are exact changes of representation. They do not create a new saving for the dense carriers. The sufficient q-slice energy and physical interval-fluctuation estimates remain unproved. Keep R206 as a useful diagnostic; do not count it as a payment of F041 W2/W4 or F043 hTail. The same is true of the R204–R205 Fourier/CRT localizations.

## A. F041 — source one actual spectral family, then apply the original packet inputs

### A01 Registered trace source supplies the spectral family and the two-cusp signed trace

The registered S01 source is Pascadi, *Large sieve inequalities for exceptional Maass forms and the greatest prime factor of n^2+1*, Proposition 3.5 (Kuznetsov trace formula), together with the already locked Drappeau 4.3/4.5 normalization. Proposition 3.5 is stated for arbitrary cusps a,b of Gamma_0(q), both signs, and positive m,n. Its positive-sign side is holomorphic + Maass + Eisenstein; its negative-sign side is Maass + Eisenstein. The Maass term uses one orthonormal basis u_j and the two Fourier rows rho_{j,a}(m),rho_{j,b}(n) of those SAME u_j; the continuous term uses the same Eisenstein cusp family at both cusps. This is the correct family-level bridge, not two separately chosen bases for the two cusps. Pascadi explicitly describes Maass cusp forms as the discrete Laplace spectrum, Eisenstein series as the continuous spectrum, and the exceptional subfamily as finite at each level.

For each actual positive level z, define one family package:
- M_z: one countable orthonormal basis of Maass cusp eigenfunctions for Gamma_0(z), with Laplace eigenvalue lambda_j and a single smooth representative U_j. Its two cusp Fourier rows RM(z,one,j,m) are read from that same U_j.
- H_z: the disjoint countable union over even weights of finite orthonormal bases of holomorphic cusp forms; RH is zero on nonpositive indices, as in the frozen consumer.
- E_z: the finite subset of the same Maass basis with lambda_j<1/4; lambda and RE are restrictions of the same family, not separately selected exceptional functions.
- Continuous family: the original finite cusp type Parameters z times real spectral parameter, with the exact native Eisenstein Fourier coefficients at both original cusps.
- The same scaling matrices, cusp-one representative, trivial character, level z, and DI Fourier normalization as the frozen source. In particular do not replace cusp 1 by an arbitrary equivalent cusp without tracking its scaling phase.

The exact source normalization already present in P3BM001ActualSquareE2W4DrappeauSignedTrace is:
  Maass mass 1/cosh(pi*t_j);
  holomorphic mass 1/(2*pi);
  continuous parameter measure 1/pi, with the printed continuous row divided by 4, hence the final sourceTrace coefficient 1/(4*pi).
The positive mark includes the holomorphic multiplier; the negative mark has no holomorphic contribution. The continuous factors (m/n)^(-it) and (mn)^(it), and the two Maass sign conventions, must be preserved exactly. The constant eigenfunction has zero nonzero Fourier coefficient; do not insert a spurious diagonal term into this two-cusp trace.

This identifies A10 (actual Maass basis existence/orthonormality/completeness/Fourier rows), A19 (finite holomorphic basis), and A21 (continuous Eisenstein cusp family and its measure) as one source-family extraction from S01, rather than three unrelated new analytic inequalities. It does NOT by itself supply S05–S08 or the ABL oldspace packet. The proposition permits any orthonormal Maass basis; choosing a Hecke-adapted basis inside each finite-dimensional Laplace eigenspace is the additional A14 oldspace/newform step below, not something to silently infer from the words “any orthonormal basis”.

### A02 A14 oldspace bridge: one eigenvalue block, one dilation family, one coefficient matrix

For each level z and each simultaneous Laplace/Hecke eigenspace block a, choose the corresponding primitive newform data and its oldspace dilations. The exact same-family interface is the existing candidate's data:
  OB z (oldspace blocks), OI z a (orthonormal oldspace basis labels), OD z a (dilation labels);
  obIdx : (Sigma a, OI z a) ≃ JMaass z;
  obEigen identifies the eigenvalue on every vector in a block;
  obE is the orthonormal basis, obF the normalized dilation family;
  obXi and obExpand give the actual basis-to-dilation expansion;
  obBasisRep and obDilationRep identify these Hilbert vectors with the SAME actual U and D functions used for the trace;
  obABL is the exact signed Fourier/Hecke relation on those dilations.
No independent U may be chosen for the trace and another unrelated family for ABL.

The already registered ABL 3.1–3.2 / (3.3) coefficient estimate gives, in the source's normalization,
  |xi_g(d)| <= C_epsilon (g/d)^(theta - 1/2 + epsilon), d|g.
With theta=7/64 and epsilon=1/8 the exponent is -17/64. Since g/d>=1 this yields a uniform coefficient bound Xi_M=C_epsilon. The actual basis and dilation label counts are each <=tau(z), so the crude Frobenius cost of the whole coefficient matrix is at most C_epsilon^2 tau(z)^2=z^o(1), which is absorbable into the fixed positive delta margin of the frozen packet budget. This is the right way to bound the complete oldspace conversion; do not pay a separate worst-case divisor loss for each basis vector and each dilation after already using Frobenius/Cauchy.

The same ABL source gives the signed row identity for both s=+1 and s=-1, positive A,n, gcd(A,z)=gcd(A,n)=1:
  R_D(s*A*n)=obLam(s,A)*e(s*(A-1)*n/z)*R_D(s*n),
with |obLam(s,A)| <= tau(A) A^(7/64).
The negative sign is not obtained by assuming a positive-frequency identity and conjugating without checking normalization; it is explicitly included in the ABL lemma. Keep the original DI Fourier normalization and cusp scaling.

For holomorphic oldspaces, use the same primitive newform/dilation decomposition within each finite weight space; the holomorphic trace basis remains the original H_z. For exceptional Maass forms, E_z is only the finite spectral restriction of M_z, so the fixed and averaged exceptional bounds use the identical rows. The continuous Eisenstein family is not an oldspace packet and remains the S01/S05 continuous component.

### A03 Exact route into the existing conditional consumer

Once A01–A02 are supplied with source/object identity, instantiate the already existing
checked_f041_from_one_oldspace_adapted_maass_family
and its holomorphic/exceptional companions to build the original eight-field ClassicalInputs on the same M/H/E/continuous family. Then consume, without changing types or assumptions:
1. f041ActualFullCusp_packet_estimate_of_native_classical_losses;
2. f041RestrictedMedium_of_classical_spectral_inputs;
3. original F041 W2/W3/W4 and diagonal/Poisson return;
4. the original hUpper physical consumer.

The actual root must still prove the source-family hypotheses (smooth representatives, PDE, cusp-zero mode, completeness, same oldspace representative identities), the exact S01 trace equality, and the original S05–S08 regular/exceptional inequalities. ABL coefficient control alone does not prove those inequalities. The full root candidate's minimum ordinary application had the source binder repair n : Nat recorded in commit 9f8c406b6af7f0068ee8191ff3927db80af7ac81, but all same-family build attempts documented so far timed out or remained queued; no new object or accepted declaration follows from that source repair.

### A04 Preserve the real original W2 status

The three accepted W2 providers remain:
- f041W2Gate_modEq: actual signed q_f congruence;
- f041W2Gate_coprime: actual cross-coprime gate;
- f041W2Coeff_norm_le: actual coefficient norm <=1/(S*Q*R*(S*R)) under the original gates.
Their strict build, kernel and axiom checks are already recorded in F041_ACTUAL_W2_BUDGET_AUDIT_20261202.md.

Still OPEN: global dyadic restriction, the actual cross-coprime class partition and its cost, the outer tuple count O(U^2 R^2 S log x), and the complete W2-to-W3 inequality on the original carrier. The source appendix's W3 square and W4 expansion/diagonal/off-diagonal split remain the required chain. The R204–R206 Wbare filters are optional alternate diagnostics, not substitutes for these missing original edges.

The priority remains the true non-diagonal signed spectral polynomial. The original diagonal and its accepted geometry are not reopened or counted as new work. Do not use the failed delta=0 Gaussian uniform cK floor; its exact obstruction is already archived.

## B. F043 — connect the actual Row family to the original full projection

### B01 Exact Row and owner structure

The existing P3BActualMediumFamily.Row already has the exact identity
  Row.fullLeft * Row.fullRight = Row.selected * Row.complement.
Its ownerBank_card theorem gives at most 13 actual complementary owners. For every owner C in the actual bank, Row.ownerAtom_in_family constructs another actual Row with the same N and the exact owner atom. The actual selected coefficient gate and beta identity are Row.selected_gate and Row.ownerAtom_beta_eq. These are real algebraic identities on the frozen HB word, not a free factorization of arbitrary coefficients.

Therefore every regular-cell consumer must quantify over the SAME Row, its SAME owner bank, and the original physical rho. The existing eventually_tagged_physical_cell_owner_saving does exactly this for highCells that satisfy physicalRegularBox, a legal three-slot partition, the original NumericGates and the actual owner atom. It consumes the original F041 ClassicalInputs; it is not an independent spectral source.

### B02 Direct full projection is the shortest remaining root route

Reuse DIRECT_FULL_PROJECTION_20261210.md. It proves the exact finite character identity
  H_0(q)-H_R(q)=L_R(q), H_R(q)=0 for q<=R,
and compares the same physical cutoff using the existing modeHighRemainderAbove_sub_conductor_le_pool. The low-beta projection theorem is uniform in every actual owner and every real threshold T_beta; choose T_beta to be the actual finite sum of |beta(m)| on its carrier, which makes the lowBeta coefficients agree with the original beta ON THE CARRIER. This pays the full projection difference with the existing log budget, no new beta truncation and no changed rho.

Consequently the original log-half hTail consumer is equivalent, up to the recorded fixed additive term 468*K0*N/log(N)^17, to the direct full raw remainder
  |modeHighRemainderAbove 0 C| <= O(N/log(N)^17)
on the exact original row scope and exclusions. This bypasses the separate deep physical-restoration detour. It does NOT prove the full raw remainder. Keep the original Brun exclusions and exact positive product cutoff.

### B03 Exact scale-row payment is useful but not exhaustive

The source-only PHYSICAL_BOX_SMOOTHING_ALL_MODULI_ROW_PAYMENT_20261210.md supplies one exact locked .12/.32/.56 occupied slot row over the full original physical modulus cap q<=N^.6, with original rho masks. Its smoothing budgets are:
- boundary correction and high-frequency tail: N^(.98+o(1));
- low-modulus Brun range: N^(.99+o(1));
- low/middle-frequency modulus reciprocity: N^(.98+o(1));
- second moment before Cauchy: N^(1.12+o(1));
- mean correction: N^(.44+o(1)).
The strict exponent margin is enough to absorb fixed N^o(1) divisor/Abel costs on this row. This is a source-level mathematical proof design, not Lean acceptance and not a certificate for every actual Row. It subsumes, rather than adds to, the earlier fixed-subfamily local payment.

### B04 Remaining exhaustive Row census and high remainder

The unresolved F043 obligation is not the algebraic Row identity or the owner-bank size. It is an exhaustive partition of every actual Row/owner/highCells occurrence into the already paid consumers (regular physical cell, one-/wide-Brun, unit-slot, low projection, fixed scale row, etc.) and the literal complementary high raw remainder, preserving the same rho, cap, owner, occupied/first conditions and exact multiplicity. The blueprint's remaining P01/P13/P57/P62 frontiers are not discharged by one row's exponent calculation or by a finite owner count.

After that census, the actual root is the direct modeHighRemainderAbove 0 C signed estimate above (or the exact remaining active algebraic remainder from the same full projection). The accepted finite comparison and source-level scale-row smoothing are not enough to bound it. Do not change the physical lambda, original rho, hMajor, hDensity, hCap, historical tests or Brun policy.

## R207 terminal status

- New exact source result: S01's registered Kuznetsov source provides one two-cusp Maass/holomorphic/Eisenstein family; A10/A19/A21 are one family-extraction package, while A14 is the Hecke/newform oldspace adapter.
- New ABL calculation: theta=7/64, epsilon=1/8 gives coefficient exponent -17/64 and uniform oldspace coefficient bound; divisor-cardinality Frobenius cost is z^o(1).
- F041 accepted W2 gates/norm reused; original W2->W3 global partition and same-family classical root still OPEN.
- F043 Row algebra/owner re-entry and direct full projection reused; one .12/.32/.56 scale row source-only paid; exhaustive P01/P13/P57/P62 and full raw high remainder OPEN.
- No production Lean source change, compilation, independent kernel replay, new accepted object, certified finite coverage or closed F formula. No new external theorem/axiom. No A/C/G19 changes.
- construction_ready=false.
