# F086 v2 — integrated finite proof DAG and construction order

Baseline: branch codex/mainline-c-f072-20261201, after design commit c7a12927c52258acd95e58b0c9e237a572cdc356. This document supersedes the global interpretation of v1 fallback-compact-medium-cap-obstruction. It integrates the original 2026-10-10 proof notes, the v1 atomic blueprint and supplements, and the 2026-12-10 isolated HB/density workspaces.

Status at authoring: **DESIGN_COMPLETE / PROOF_OPEN / CONSTRUCTION_STARTABLE**. “Design complete” means every terminal supplier, branch, exact output and stop condition is now assigned a finite node. It does NOT mean any open theorem below is proved. Formalization starts only after this DAG is frozen. No new axiom, sorry, admit, native_decide, unsafe, or unverified external theorem is permitted.

## 0. Scope lock and root theorem

This plan targets only the locked S1 terminal consumed by F086, namely **exists_S1_joint_count_le_saved** in **ImbalancedChen/P5ZU1011OriginalCountIntegral.lean**. It does not silently generalize to every mask, a different endpoint, or the full strong Goldbach theorem. The exact formula, coefficient definitions, rank cap 11, endpoint, and constants remain unchanged.

The terminal theorem has four independent inputs:

1. **hendpoint**: fixedJointIntegral(empty) + harmonicIntegral(n,K0) ≤ savedU1011;
2. **hden**: eventual upper bound for the physical fallback density physicalDensitySum(Q,rho);
3. **hswitch**: eventual bound for the fallback signed prime-product error signedAP;
4. **hpp**: eventual bound for the ordinary joint-presieved signed prime-product error jointAP, uniformly for every admissible common-beta parameter selected by the reduction.

The root then invokes **exists_original_joint_presieved_reduction**, chooses its common beta, and combines the four inputs to obtain the unchanged savedU1011 terminal. The constants stay literal:

- **K0 = 67619 / 10000**;
- **savedU1011 = 408427750921032759710349 / 604462909807314587353088**.

The three analytic inputs are not interchangeable:

- **rho = attachedUpperCoefficient 1 thirdPrefixRho precision policy id** and its own Q belong to the fallback signed/density branch;
- **jointPresievedSigma** belongs to the ordinary joint-AP branch;
- the old **presievedSigma** is not a substitute for **jointPresievedSigma** on W16 marks.

No coefficient equality between these three objects may be asserted unless a separate exact theorem proves it.

## 1. Corrections to the previous obstruction audit

### 1.1 The 153/256 cap is a Medium-only necessary condition

The first three M inequalities imply

\[
Q_1Q_2Q_3 < c_0^{-7/256}x^{153/256-23\sigma/4}.
\]

Thus a coefficient with support exponent above 153/256 cannot be assigned to a Medium atom satisfying those gates. The previously constructed compact-family witness with exponent at least 0.5978 is a valid guard against a blanket Medium licence.

It is NOT a counterexample to the complete prime-product insertion. The original proof has three mutually exclusive high-rank branches:

- one selected Medium slot, where all four M gates are mandatory;
- exactly one long slot, handled by the one-long Brun estimate;
- exactly two long slots, handled by the two-long Brun estimate.

The high-support compact family must be routed to a no-Medium branch. The branch selector must prove that it has exactly one or two long slots. If it produces zero or three long slots, construction stops and the partition must be redesigned. Do not force that family through M.

### 1.2 The W query-scale gap is resolved for the actual prescription

The actual W medium supplier sets

\[
A=\operatorname{innerQuery}(x,U,\zeta)=Ux^{-\zeta},
\qquad
\sigma=\zeta/2000.
\]

Consequently log(U/A)/log(x) = zeta; this is not an arbitrary scale ratio. The source-only W numeric-gate proof lifts the local W-factor reserves at A to the four M gates at U. In particular:

- gate 1 uses Q1 ≤ A < U*x^(-sigma);
- gate 2 pays x^(2*zeta);
- gate 3 pays x^zeta;
- gate 4 pays x^(23*zeta/16).

The source proof uses the stronger local reserves delta ≥ 1024*zeta and the original chart-scale lower bound. The earlier abstract endpoint audit did not include this actual query prescription and is superseded for this branch. The W module still needs production compilation, direct-dependency audit and root integration.

### 1.3 Raw-height Gram is not Kuznetsov

**Part3ActualCommonHeightKFactorizationFullGram** and the raw common-height packet modules do not by themselves prove the automorphic spectral identity. Their own boundary audit records that the exact Kuznetsov normalization, cusp/Eisenstein spectral measure, signs, scaling matrices and positive Plancherel measure are not supplied. They cannot be cited as a completed M proof.

## 2. Exact target interfaces

The production target types are already declared in **ImbalancedChen/Part3DistributionTargets.lean**.

For a Medium atom, the required data are:

- one-bounded alpha, supported in one interval [U,2U], with every supported integer rough above the common cutoff;
- beta, supported in [V,2V], with |beta(m)| ≤ tau(m)^B for one fixed B;
- three one-bounded gamma_i, each supported in [Q_i,2Q_i] and each supported modulus coprime to the target integer a;
- one uniform auxiliary Siegel–Walfisz estimate for alpha, with the same constants for every atom in the family;
- all four original M inequalities:
  \[
  Q_1 < Ux^{-\sigma},
  \]
  \[
  U^2Q_2Q_3^2 < x^{1-8\sigma},
  \]
  \[
  |a|^{7/32}UQ_1Q_2^5Q_3^2 < x^{2-15\sigma},
  \]
  \[
  U^{1+7/16}Q_1Q_2^{5-7/16}Q_3^{2+7/16}<x^{2-15\sigma}.
  \]

The exact local output is **RestrictedMediumTarget**: for every requested logarithmic saving A, the three-modulus weighted discrepancy is at most C_A*x/(log x)^A, uniformly over the fixed atom family and all allowed residue data. The constant and lower threshold are chosen before the atom, not separately per cell or per frequency.

The global output is **UniformPrimeProductTarget**: the exact primeProductSignedError for the actual coefficient is O_A(x/(log x)^A). This is the only output consumed by signedAP and jointAP.

## 3. Atomic DAG — actual coefficient and three fixed modulus groups

These nodes produce the exact gamma_1 gamma_2 gamma_3 coefficient factorization. The assignment must be fixed on the whole box before the prime tuple or residue is evaluated.

| ID | Complete inputs | Single output | Supplier / status |
|---|---|---|---|
| C01 | actual small Rosser support, actual rough first-exit support, their literal coefficients | exact small/rough product identity for every integer, including zero | smallRoughRho_mul; existing canonical |
| C02 | ordered rough-prime slot box, frozen label assignment | one deterministic assignment word for every slot tuple | ActualFrozenSelectedPairAssignment; existing canonical |
| C03 | assignment word, three slot groups, normalized factorial convention | exact finite three-group regrouping identity | ActualFrozenSlotCoefficientRegrouping.actualFrozenSelectedPair_signed_regroup; existing canonical |
| C04 | C03 and the actual normalized prime-slot coefficient | each of the three group coefficients is bounded by 1 | actualPrimeSlotBox_normalized_abs_le_one; existing canonical |
| C05 | C02, actual slot supports and actual factor witness a,b,c | every group modulus lies in its prescribed interval and is bounded by the corresponding factor | actualFrozenSelectedPair_group_support; existing canonical |
| C06 | each prime in the actual rough universe, target N | every group modulus is coprime to N | derive from mem_roughPrimeUniverse_not_dvd, prime support and product coprimality; no premise |
| C07 | rough rank bound R = floor((5/8)/rho) and assignment-word cardinality | number of assignment words is at most 3^R, independent of N | actualFrozenSelectedPairAssignment_uniform_card; existing canonical |
| C08 | group factorial normalizations and C07 | one explicit finite scalar norm, independent of atom and N | exact factorial arithmetic; no hidden per-box scalar |
| C09 | small Rosser factor e and C03 | attach the small coefficient exactly once to the designated group, preserving the exact convolution identity and one-bound | C01 + C03 + actualSmallRosserPlus_abs_le_one; prove as one adapter |
| C10 | C03–C09, actual W/ordinary coefficient definition | exact three-group convolution for the actual coefficient, not merely a pointwise factor witness | still needs adapter proof |
| C11 | actual rough-prime universe and global squarefree condition | exact collision-free coefficient equals the relaxed tensor coefficient plus a separately bounded collision remainder | source-only collision/Fourier design; collision bound open |
| C12 | original rank and exponent bounds | Q ≤ N^ThetaLoc, ThetaLoc < 3/5, and the original two strict product budgets 20*zeta+ThetaLoc < 1, 40*zeta+3*ThetaLoc/2 < 1 | existing coefficient endpoint lemmas plus exact parameter audit |
| C13 | C10–C12 | one fixed finite scalar/tensor family satisfying the original coefficient compiler hypotheses | open adapter; no atom-dependent reassignment |
| C14 | C13 instantiated once with ordinary15 and once with W16 | two separate exact coefficient families: presievedSigma and jointPresievedSigma | two separate adapters; no cross-identification |

The fixed-group compiler is not to be rewritten from scratch. Its production suppliers are **ActualFrozenSlotCoefficientRegrouping.lean** and **ActualFrozenSelectedPairAssignment.lean**. The remaining work is the exact adapter from the actual small/rough coefficient and the ordinary/W coefficient definitions to the fixed group coefficients, plus the collision remainder and uniform scalar accounting.

## 4. Atomic DAG — order-three Heath–Brown selection and the Medium atom

The HB factorization is applied to the original prime-product variables, not to the three modulus groups. These are two different tensorizations and must remain distinct.

| ID | Complete inputs | Single output | Supplier / status |
|---|---|---|---|
| H01 | original labelled prime-product variables and common rough cutoff Z | exact order-three HB identity for every original von Mangoldt slot | existing HB identity; verify exact coefficient and endpoint conventions |
| H02 | H01 and fixed dyadic intervals for every HB slot | finite dyadic decomposition with exact half-open ownership | existing dyadic suppliers; audit endpoints |
| H03 | all slot lengths and original complete-product upper/lower bounds | deterministic first-Medium selector; if none, a no-Medium classification certificate | P5ActualHBSelectedMediumRole candidate; isolated compile only |
| H04 | selected slot index and its dyadic interval [2^k,2^(k+1)] | exact selected coefficient for each of the three HB roles | P5ActualHBSelectedTensor candidate; isolated compile only |
| H05 | selected logarithm role | normalized factor log(n)/log(2^(k+1)) bounded by 1, with the exact scalar log(2^(k+1)) retained outside | selected-tensor candidate; verify scalar is paid once |
| H06 | selected role, selected slot and all remaining slots | exact alpha-times-complement tensor identity | selected-tensor + complement-fibre candidates; isolated compile only |
| H07 | complement tuples and their product m | exact antidiagonal fibre convolution defining beta(m) | P5ActualHBComplementFibres; isolated compile only |
| H08 | H07, at most five normalized complementary factors | |beta(m)| ≤ tau(m)^5 and the exact support interval | P5ActualHBBetaSupport / P5ActualHBBetaDivisor; isolated compile only |
| H09 | all HB roles and the common Z | one common rough cutoff for alpha and every rough complementary slot | still needs actual-policy adapter |
| H10 | selected role and common cutoff | alpha is one-bounded, supported on [U,2U], and rough above Z | selected-role adapter; open |
| H11 | alpha profile after Fourier separation | alpha has the exact e(n) h(n) n^(it) form, with |e|≤1, |h|≤1 | open adapter |
| H12 | H10–H11 and Part3RoughAuxiliarySWChartBudget | one UniformAuxiliarySW estimate with constants fixed before the atom | existing rough-SW chart suppliers; actual profile instantiation open |
| H13 | H06–H12 and C13 | a fully populated MediumAtom with every field proved, including beta and all three gamma factors | open adapter |
| H14 | H03 and original complete-product lower/upper bounds | no-Medium high-rank tuple has at least one and at most two long slots | direct proof from the original short/long cutoffs; must be checked before using Brun |
| H15 | H14 and the same fixed slot order | disjoint one-long and two-long subfamilies whose union is exactly the no-Medium family | open finite partition adapter |

### Actual W profile and Fourier separation

The actual W profile is no longer an unspecified function. The isolated source-only suppliers **P5WPrimeLogProfile**, **P5WActualPrefixProfileBinding**, and **P5WActualAllPrimeProfiles** bind the reciprocal-log and smooth factors on the four prefix primes and every labelled retained rough prime. They preserve the small Rosser multiplier outside the Lambda/log replacement.

The generic **P5HBLogChartExtension** and **P5HBLogFourierSlots** supply a compact Schwartz extension and exact Fourier inversion. They do not yet prove the quantitative uniform Fourier norm required by the prime-product estimate.

| ID | Complete inputs | Single output | Supplier / status |
|---|---|---|---|
| V01 | actual W profile definitions and the original smooth transition | exact equality between the original W weight and the product of actual prime-slot profiles | P5WActualAllPrimeProfiles; isolated compile + kernel replay |
| V02 | actual reciprocal-log profile and prime domain p≥2 | smooth extension agreeing exactly with 1/log p on the prime domain | P5WPrimeLogProfile; isolated compile + kernel replay |
| V03 | V01–V02, selected HB intervals and original complete-product scale | one actual multivariable log-coordinate profile with the unchanged small sieve multiplier outside | adapter still open |
| V04 | V03 and fixed dimension bound R | compactly supported Schwartz extension agreeing on the entire owned dyadic box | generic P5HBLogChartExtension; isolated compile only |
| V05 | V04 and derivative order s > dimension/2 | explicit uniform mixed-derivative bounds ||partial^alpha F||∞ ≤ C_s (log x)^(C_s) for all required multi-indices | open; this is the actual quantitative chart task |
| V06 | V05, compact support and Sobolev/Fourier inequality | ||Fourier(F)||_1 ≤ C (log x)^C, uniformly over every box and action | open |
| V07 | V06 and Fourier inversion | exact separated mode sum with total coefficient norm at most C(log x)^C | P5HBLogFourierSlots identity plus quantitative V06; open |
| V08 | V07, selected alpha/beta and fixed gamma groups | one common finite Fourier/tensor family, with all scalar factors retained exactly once | open |
| V09 | V08 and C13 | total Fret discrepancy is bounded by the sum of the branch estimates plus an explicitly paid Fourier tail | open |

The Fourier norm may not be replaced by mere integrability. It must be quantitatively polylogarithmic and uniform in the box, dyadic labels, selected role, residue and N.

## 5. Atomic DAG — actual numeric M gates

The four M gates are proved from the same actual factor witness used by the coefficient compiler. The scale A is fixed to U*x^(-zeta).

| ID | Complete inputs | Single output | Supplier / status |
|---|---|---|---|
| G01 | actual nonzero ordinary15 coefficient, original common-beta parameters, medium U | actual factor witness a,b,c and exact product identity | P5OriginalPresievedMediumNumericGates; source-only / uncompiled |
| G02 | actual nonzero W16 jointPresievedSigma, same U and W parameters | actual factor witness a,b,c and exact product identity | P5OriginalJointPresievedWFactors; source-only / uncompiled |
| G03 | G02 and A = innerQuery(x,U,zeta) = U*x^(-zeta) | local W-factor reserves at A | W factor supplier; isolated scale-factor evidence, exact adapter still uncompiled |
| G04 | G03, delta ≥ 1024*zeta, sigma=zeta/2000 | M gate 1 | direct positive-power comparison |
| G05 | G03–G04 | M gate 2 | pay x^(2*zeta) against delta |
| G06 | G03–G05 and |a| original endpoint | M gate 3 | pay x^zeta against delta |
| G07 | G03–G06 | M gate 4 | pay x^(23*zeta/16) against delta/2 |
| G08 | G01 and ordinary15 local reserves | all four M gates for ordinary15 | source-only / uncompiled |
| G09 | G02–G07 | all four M gates for W16 | source-only / uncompiled |
| G10 | G08–G09 and C13 | one uniform numeric-gate certificate for every actual coefficient atom in the correct family | open adapter |

The W source module **P5OriginalJointPresievedWMediumNumericGates** explicitly implements G03–G07. The ordinary module **P5OriginalPresievedMediumNumericGates** is a separate supplier. Both must be compiled and checked against the literal MediumAdmissible fields in Part3DistributionTargets.

## 6. Atomic DAG — local Restricted Medium theorem

The original source proof is **proof-library/source/distribution-medium-completion-20261010.txt**, together with **lichtman-medium-rough-sw-explicit-20261010.txt** and **lichtman-S1-Poisson-spectral-return-20261010.txt**. Its finite established-input boundary is explicit: uniform prime/Mobius Siegel–Walfisz, Shiu divisor sums, primitive multiplicative large sieve, Weil Kloosterman bound, Kuznetsov, regular spectral large sieve, and ABL/Pascadi exceptional estimates with the Kim–Sarnak exponent. These are theorem suppliers to prove or import from an already trusted formal library; they are never new axioms.

| ID | Complete inputs | Single output | Supplier / status |
|---|---|---|---|
| M01 | MediumAtom alpha interval, beta divisor bound, gamma factors, all four gates | exact finite medium sum and all endpoint conventions | Part3DistributionTargets; interface exists |
| M02 | M01 and fixed A | Gevrey majorant equal to 1 on the target interval, compact support in the prescribed enlargement, derivatives of every required order | proof-note construction; Lean implementation open |
| M03 | M02 and derivative bounds | Fourier transform decay and explicit L1/L2 norms with constants independent of atom | open |
| M04 | M03 and beta bound tau^B | truncate beta at the original divisor range; tail is O_A(x/log^A x) | Shiu + divisor tail; open |
| M05 | M04 and gcd(q_i,a)=1 | remove nonprimitive shifts by exact gcd decomposition; total divisor loss absorbed into fixed tau^B | primitive large sieve + divisor estimate; open |
| M06 | M05 and exact product support | restore exact product and remove squarefree/collision relaxation; explicit collision error paid separately | C11 collision supplier; open |
| M07 | M06 and UniformAuxiliarySW | preliminary diagonal/S1 variance bound x^(1-sigma/6+o(1)) | source proof uses auxiliary SW and primitive large sieve; Lean proof open |
| M08 | M07 and Poisson packet | exact additive Poisson completion to the Kloosterman packet, preserving signs and normalization | existing Poisson modules are partial; exact bridge open |
| M09 | M08 and Weil bound | complete-modulus Kloosterman contribution and all boundary terms bounded with explicit powers | open adapter |
| M10 | M09 and the actual normalized spectral kernel | exact Kuznetsov identity including cusp, holomorphic, Maass and Eisenstein terms with the original scaling matrices and positive spectral measure | NOT FORMALIZED; critical mathematical/Lean root |
| M11 | M10 and regular spectral packet | regular spectrum contribution bounded by the regular large-sieve polynomial | Part3ZRegularSpectralPolynomial is algebraic only; analytic supplier open |
| M12 | M10 and exceptional spectral packet | exceptional contribution bounded using the ABL/Pascadi estimate and Kim–Sarnak 7/32 exponent | Part3ZExceptionalSpectralPolynomial is algebraic only; analytic supplier open |
| M13 | M11–M12 and common spectral cutoff | cutoff tail and exceptional tail paid uniformly, with the same residue mask and tensor coefficients | open |
| M14 | M07, M09, M13 and fixed sigma>0 | total discrepancy O_A(x/log^A x) for every A | exact power/log absorption; open |
| M15 | M01–M14 | RestrictedMediumTarget for the complete fixed MediumAtom family | open theorem; no axiom wrapper |

The raw common-height Gram work is useful algebra, but M10 must identify the exact automorphic spectral transform and Plancherel measure. A raw finite Gram matrix is not a substitute. The existing **Part3ActualCommonHeightKFactorizationFullGram** source itself lists this boundary.

## 7. Atomic DAG — no-Medium long branches and low rank

The high-rank no-Medium family is handled by the original direct Brun route, not by M. The source is **proof-library/source/direct-brun-long-branches-root-20261010.txt**.

| ID | Complete inputs | Single output | Supplier / status |
|---|---|---|---|
| L01 | coefficient rank at most 2, rough-prime cap p < N^(19/96), small beta bound | modulus support below N^(1/2-epsilonL) for one fixed positive epsilonL | exact exponent arithmetic |
| L02 | L01 and one-bounded coefficient | low-rank signed prime-product error O_A(x/log^A x) by the original BV range | classical BV / existing prime AP suppliers; exact adapter open |
| L03 | L02 and von Mangoldt prime-power decomposition | prime powers and labelled tuple collisions paid separately | Part3PrimeProductVonMangoldt-type suppliers; audit exact range |
| B01 | H14–H15 and one long slot | exact one-long sum with short complement coefficient and same rho | Part3LongSlotBrunTransfer / Part3LongSlotBrunNormalization; audit exact match |
| B02 | B01, upper/lower Brun weights and smooth interval | one-long error O_A(x/log^A x) with explicit divisor norm | direct-Brun proof note; adapt existing module |
| B03 | H14–H15 and two long slots | exact two-long sum; both long variables remain separate | Part3TwoLongRoughSigned / Part3TwoLongSmooth; audit exact match |
| B04 | B03 and the two independent zero-frequency axes | both zero axes are removed separately; nonzero-frequency term retained | direct-Brun proof note; no diagonal shortcut |
| B05 | B04, Weil bound, smooth progression estimate and divisor mean | two-long error O_A(x/log^A x) | existing two-long suppliers plus direct-Brun adapter |
| B06 | L03, B02, B05 | exact disjoint low-rank / one-long / two-long partition of the no-Medium PP sum | open recombination lemma |

No-medium classification stop signal: if H14 does not prove at least one and at most two long slots for every high-rank tuple, B01/B03 are not applicable. Do not invent a zero-long or three-long estimate under these theorem names.

## 8. Atomic DAG — global prime-product insertion and Fret

| ID | Complete inputs | Single output | Supplier / status |
|---|---|---|---|
| P01 | C13, H01–H15, G01–G10, M15, L01–L03, B01–B06 | exact finite partition of every coefficient term into low-rank, Medium, one-long or two-long | open compiler theorem |
| P02 | P01 and V01–V08 | exact Fourier-mode expansion with the same coefficient and fixed scalar norm | open |
| P03 | M15, B02, B05, L02 and P02 | every branch has its requested x/log^A bound with the same A chosen large enough for all polylog factors | open |
| P04 | P03 and C11 | collision, prime-power, sharp-interval smoothing, endpoint and truncation errors each paid in a separate reserve | open |
| P05 | P04 and the fixed finite assignment cardinality | total Fret discrepancy bounded by O_A(x/log^A x) | open |
| P06 | P05 and exact primeProductSignedError definition | UniformPrimeProductTarget for one supplied coefficient family | open theorem |
| P07 | P06 instantiated with jointPresievedSigma | ordinary jointAP bound, uniformly for every admissible common beta | feeds hpp; open |
| P08 | P06 instantiated with attachedUpperCoefficient and its exact Q/rho | fallback signedAP bound, with the actual rank-weight sum over k<12 | feeds hswitch; open |

The two instantiations P07 and P08 are separate. A proof of one does not close the other. The coefficient identity, modulus cap, roughness and fixed group assignment must be checked independently for each.

## 9. Atomic DAG — ordinary density and fallback density

The 2026-12-10 isolated density chain gives useful reusable work, but it is not yet imported into the production root.

| ID | Complete inputs | Single output | Supplier / status |
|---|---|---|---|
| D01 | exact ordinary jointPresievedSigma and fixed-cell ownership | physical density equals the native row sum | P5ZU1011NativeDensityHarmonicTransport; isolated compile + kernel replay |
| D02 | D01 and exact totient mass identity | normalized physical density equals owner-cell sum | same isolated chain; kernel replay |
| D03 | ordinary density-error bound and moving-mask endpoint | density error tends to zero uniformly in outer masks | P5ZU1011NativeDensityErrorPayment; isolated compile + standard-axiom audit; duplicates names in old provider |
| D04 | D01–D03 | normalized ordinary physical density minus ordinary native mass tends to zero | P5ZU1011NativeDensityLimitTransport; isolated compile + kernel replay |
| D05 | D01–D04 and common-beta endpoint budget | actual ordinary density comparison consumed by exists_original_joint_presieved_reduction | adapter to P5OriginalJointPresievedDensityBudget; not root accepted |
| D06 | actual fallback attachedUpperCoefficient, unpaired primebox and original cell partition | exact unpaired fallback primebox identity | P5ZU1011NativeUnpairedPrimeBox; isolated compile, strict audit pending |
| D07 | D06 and mixed-region partition | exact regional step integral with original endpoints | P5ZU1011MixedRegionPrimeCore / P5ZU1011NativeRegionalStepIntegral; isolated compile, strict audit pending |
| D08 | D07 and original-band decomposition | exact equality with original switched bands, including all knots and open/closed endpoints | P5ZU1011NativeUnpairedBands; timed out, open |
| D09 | D08 and harmonic majorant | tendsto_unmasked_fallback_harmonic for the actual fallback coefficient | P5ZU1011NativeUnpairedFallbackHarmonic; timed out, open |
| D10 | D09 and exact K0 integral | eventual fallback physical-density bound hden | open |
| D11 | P08 and actual fallback source | eventual fallback signedAP bound hswitch | open |
| D12 | D05 and P07 | ordinary jointAP/density inputs to the common-beta reduction | open adapter |

The isolated **NativeDensityErrorPayment** duplicates theorem names in **P5ZU1011SameRhoDensityErrorZero**. It must either replace the old provider in a single canonical import path or be moved into a unique namespace. Do not co-import both providers.

The unpaired fallback route is not accepted as a replacement for P08. The fallback count boundary audit still requires the actual pointwise action/count inequalities and the signed PP remainder. The harmonic limit alone does not prove the count bound.

## 10. Atomic DAG — H248 real actions and endpoint

The H248 subgraph remains mandatory. **F086OrdinaryGapAudit.lean** exhibits a consumed cell (315,212,113,49) with a strictly positive defect between the ordinary limit and the enhanced native cost, bounded below by 4*H248(2)/R. Therefore the ordinary baseline cannot replace H248.

The v1 documents **h248-real-actions-causal-design.md** and **n48-witness-directed-cost-audit.md** remain the detailed source audit. The following are the finite execution nodes; the action families are indexed finite data, not unbounded manual work.

| ID | Complete inputs | Single output | Supplier / status |
|---|---|---|---|
| J01 | exact H248 data file and expected digest | byte-identical adopted 248 table and 200-cell data | current adopted table; verify source hash |
| J02 | H248 table values and original definitions of h/H | exact pointwise H248 upper function, with endpoint and clamp semantics | Part5AdoptedH248Data / main certificates; partial |
| J03 | P2 action-state semantics, actual U11 adaptive weight | one exact ActionRecord type with its parent, child, gate, average and cost fields | generic P2 action modules; adapter open |
| J04 | all W1 action records (70) | every W1 record passes its finite rational side conditions | finite verifier; actual table feedback still open |
| J05 | all W2 action records (36, including the 33 new midpoint actions) | every W2 record passes its finite rational side conditions | finite verifier; actual table feedback still open |
| J06 | seed J0 and the seven actual feedback windows | exact seven-term seed feedback identity | P2EnhancedSeedActualFeedbackAssembly; isolated/source evidence, count link open |
| J07 | J06 and seed recurrence | exact four seed updates and final seed lower bound | second-seed-certified-finite-feedback.tex; finite rational verification open |
| J08 | one W1/W2 action record and actual PP theorem P07/P08 | action count identity = main term + signed PP remainder + prime-power remainder | open generic action theorem |
| J09 | J08, the exact action's lower/upper kernel and error budget | pointwise actual action feedback inequality for that record | open |
| J10 | J09 and finite W1/W2 banks | all 70 W1 and all 36 W2 actual feedback inequalities | open finite indexed proof |
| J11 | J07 and J10 | full 248-step recurrence, including stages 24, 56, 120, 184, 248 | P2SimultaneousTableIteration plus actual adapter; open |
| J12 | J11 and adopted H248 data | actual H248 pointwise bound on the full owned region, with priority and overlap rules | open |
| J13 | J12 and fixed-cell partition | exact fixedJointIntegral(empty) representation by the H248 cells | P5OriginalActualTableFeedback is source-only feedback integral, not action/count proof |
| J14 | N48 witness archive, expected archive SHA, expected member path/size/SHA and generator SHA | verified witness bytes and verified replay provenance | not byte-verified |
| J15 | J14 and rational Q80 arithmetic | exact directed-rounding proof of the 48-point four-min certificate | open Lean verifier |
| J16 | J13 and J15 | fixedJointIntegral(empty) + harmonicIntegral(n,K0) ≤ savedU1011 | hendpoint; open numerical terminal |

The action feedback proof must use the same PP theorem as P07/P08. It must not assume its conclusion as a premise. This dependency points from P07/P08 into J08–J10, then into J11–J16, and finally into the root. There is no cycle.

## 11. Final terminal DAG

| ID | Complete inputs | Single output |
|---|---|---|
| R01 | D05/D12 and the original common-beta model | one admissible beta and its exact endpoint budget |
| R02 | D10 and fixed K0 | fallback physical-density input hden |
| R03 | D11 | fallback signedAP input hswitch |
| R04 | P07 uniformly over the beta chosen in R01 | ordinary jointAP input hpp |
| R05 | J16 | exact numerical endpoint hendpoint |
| R06 | R01–R05 and the unchanged theorem hypotheses | exists_S1_joint_count_le_saved |
| R07 | R06 and the imported root | kernel-checked F086 terminal, with #print axioms containing only permitted standard Lean axioms |

## 12. Construction order and acceptance gates

The graph is now finite. Formalization proceeds in this order, and no later stage may be used to hide an earlier failed gate.

1. **First construction target:** compile and directly audit the actual ordinary/W medium numeric suppliers: **P5OriginalPresievedMediumNumericGates**, **P5OriginalJointPresievedWFactors**, **P5OriginalJointPresievedWMediumNumericGates**. Confirm their output matches every field of MediumAdmissible. This is the smallest ready bridge and does not pretend to prove M.
2. Restore and directly audit the isolated HB candidate chain: selected role, selected tensor, complement fibres, beta support/divisor, double-normalized convolution, actual W prime profiles, generic chart extension and Fourier inversion. Reuse verified .olean objects by SHA; do not rebuild if the exact object is available.
3. Prove V05–V09, the quantitative actual W chart/Fourier norm and its uniformity.
4. Prove C10–C14 and H13: exact actual gamma groups, small-beta attachment, alpha/beta binding, and fully populated MediumAtom.
5. Prove M02–M15, starting with the exact Gevrey/Poisson/primitive-SW prefix, then the full Kuznetsov and regular/exceptional spectral suppliers. No raw Gram shortcut.
6. Prove H14–H15 and B01–B06, then L01–L03; assemble P01–P08.
7. Complete D06–D12 and J01–J16, preserving the separate coefficient identities and the exact H248 action feedback.
8. Close R01–R07 and only then label F086 terminal PASS.

Acceptance for every Lean module: exact source SHA, exact .olean SHA, successful import in a fresh downstream file, kernel replay, and #print axioms. Isolated compilation is not production acceptance. A candidate source file or checkpoint is not a compiled proof unless its source and object hashes match.

## 13. Stop signals

Stop the relevant branch immediately if any of the following occurs:

- a medium atom lacks one of the four M gates, roughness, beta divisor bound, or uniform auxiliary SW;
- any constant in the Medium or Fourier family depends on the individual atom/cell;
- the actual Fourier L1 norm is only known finite but not uniformly polylogarithmic;
- a gamma coefficient changes the actual jointPresievedSigma or fallback attachedUpperCoefficient;
- a high-rank no-Medium tuple has zero or at least three long slots;
- the exact Kuznetsov normalization or positive spectral measure is missing;
- a one/two-long theorem drops one zero-frequency axis or changes the residue mask;
- the H248 action proof uses the desired PP bound circularly or substitutes the ordinary baseline;
- the N48 archive/member hash fails;
- the final integral endpoint is only floating-point verified;
- a source/object hash mismatch, nonstandard axiom, or unverified import appears.

No numerical parameter, endpoint, coefficient, rank cap, or original theorem hypothesis may be altered to bypass a stop signal.

## 14. Current evidence classification

**Canonical reusable code:** Part3DistributionTargets, ActualFrozenSelectedPairAssignment, ActualFrozenSlotCoefficientRegrouping, the rough auxiliary-SW chart modules, the existing one/two-long modules, the existing prime-product error definitions, and the current H248 fixed-cell infrastructure. Each still needs exact downstream import and root audit.

**Isolated compiled candidates, not production accepted:** HB selected role/tensor, complement fibres, beta support/divisor, double-normalized convolution, HB Fourier slots, generic HB chart extension, actual W prime profiles, native density error/harmonic/limit transport, unpaired primebox and regional step integral. Reuse only after restoring the exact archived source/object pair and replaying it downstream.

**Known open mathematical roots:** quantitative actual W mixed-jet/Fourier norm; complete MediumAtom adapter; the RestrictedMediumTarget spectral proof including the full Kuznetsov/Plancherel bridge; exact global PP recombination; fallback hden/hswitch; actual H248 action feedback and N48 endpoint.

**Explicitly not accepted:** the previous global reading of the 153/256 cap as a counterexample to F086; raw-height Gram as Kuznetsov; ordinary-limit substitution for H248; the unpaired fallback harmonic timeout as a proof; any isolated candidate as a root closure.

This is the frozen F086 v2 proof design. The first formalization task is G01–G10, beginning with the actual W/ordinary numeric-gate source modules.
