# F086 V36 — canonical presieved medium query, exact coefficient ABI, and terminal DAG

Baseline: V35 commit `098d1d4af89407bfa808937c3344a69d370dfe9a`. Scope remains F086 / S1 / b=3/4 / original U10+U11 with E=false. Design only: this commit adds no Lean source, no build, no numerical replay, and no mathematical assumption. It records the selected coefficient route and resolves the apparent W medium-query scale mismatch for that route.

## 0. Frozen terminal target

For every `delta>0), eventually for even N:
```lean
currentChenUpsilon10 N + currentChenUpsilon11 N (fun _ => False)
  ≤ (P5OriginalCoefficientArithmetic.savedU1011 + delta)
      * singularNormalization N
```
This is the actual S1 terminal, not merely a finite coefficient identity or a numerical H248 certificate. The original fallback, ordinary source, positive density, signed AP/prime-product error, centre correction and all normalizations must each occur exactly once.

## 1. Critical coefficient correction: select the NEW joint presieved coefficient

There are two different coefficient families in the current source tree:

1. The old eta-native coefficient `sigma n N eta E q` from `P5ZU1011OriginalSixteenJointNearCapModulusConvolution`.
2. The new common-beta ALL16 coefficient `jointPresievedSigma n N eta w B E q` from `P5OriginalJointPresievedCompiler`.

They are not equal. The source comment and 2026-12-10 recovery record explicitly say so. V36 selects **(2)** as the canonical F086 count/medium route because it has one exact ALL16 source compiler, one actual W mark factorization, and one same-coefficient count/VM/HB path. Do not import a density, signed error, lower attachment, or PP theorem for (1) and silently apply it to (2).

Exact definitions:
- `jointMarks = ordinaryTuples.sigma rowSupport`;
- `jointSupport = jointMarks.image modulus`;
- `jointPresievedSigma q = sum of rowCoefficient over the exact q-fibre`;
- `jointDensity = physicalDensitySum jointSupport jointPresievedSigma`;
- `jointAP = sum jointPresievedSigma * chenQuotientPrimeAPError`;
- `jointCentre = sum jointPresievedSigma * chenCentrePrimeAPCount`.

Existing source declarations include `joint_modulus_injective`, `jointSigma_eq_row`, `jointSigma_abs_le_one`, `joint_exact_pushforward`, and `original_joint_source_upper`. The last gives the exact source inequality
```
U10 + U11(false)
 ≤ original switched fallback
   + trueLogarithmicIntegral(N) * jointDensity
   + jointAP - jointCentre.
```
This is the correct count receiver for this route. It does not itself bound `jointAP), and it does not prove the density comparison.

The old lower object `actualLowerSmallRoughRho` in `ActualLowerSmallRoughAttachment.lean` remains valid reusable work for its original lower coefficient. It is NOT a theorem about `jointPresievedSigma`; do not splice it into this route without an exact coefficient identity.

## 2. W medium-query scale mismatch: resolved for the NEW presieved route

### 2.1 Exact source interfaces

The new W source module `P5OriginalJointPresievedWFactors` has the actual active-mark theorem `active_joint_W_mark_factors`. Its inputs are an actual W tuple, actual row-support mark, and nonzero `jointPresievedSigma` coefficient. Its output supplies:
- actual common-beta small factor e and actual rough factor d;
- canonical original rough tail and its exact product;
- exact natural factorization of `fullPrefix(t) * r` by the three completed factors;
- for every `1≤A≤N^(1/3)`, the same factors satisfy the three native positive monomial reserves at the actual W-cell `deltaW>0`:
  ```
  A^2 * b * c^2 ≤ N^(1 - 3 deltaW)
  N^(7(1+3 kappa)/32) * A * a * b^5 * c^2
      ≤ N^(2 - 3 deltaW)
  (A*c/b)^(7/16) * A * a * b^5 * c^2
      ≤ N^(2 - 2 deltaW).
  ```
  The common-beta integer e is attached only in the original third group. No old-`sigma` equality is used.

The source module `P5OriginalJointPresievedWMediumNumericGates` defines `exists_W_medium_numeric_threshold`; `P5OriginalAllSixteenPresievedMediumNumericGates` combines it with the ordinary-15 presieved gates into `exists_actual_all16_medium_numeric_threshold`. Their medium query range is
```
x^(2*zeta) ≤ U ≤ x^(1/3 + zeta/2),
zeta = kappaMax/16 ≤ 1/128,
sigma = zeta/2000.
```
These are source-only/uncompiled declarations in the repository snapshot; V36 supplies the exact query instantiation and proof steps, not a compile claim.

### 2.2 One exact query choice for every actual W and ordinary mark

Choose, uniformly for the whole ALL16 family,
```
U(N,x) := x^(2*zeta).
A(N,x) := innerQuery(x,U,zeta) = U*x^(-zeta) = x^zeta.
```

All query gates are immediate:
1. `x^(2*zeta) ≤ U` by equality.
2. `U ≤ x^(1/3+zeta/2)` because `2*zeta ≤ 1/3+zeta/2`, equivalent to `zeta≤2/9), and `zeta≤1/128`.
3. `1≤A` because `x>1) and `zeta>0`.
4. Since `x≤C*N` and `zeta<1/3), eventually `A=x^zeta≤(C*N)^zeta≤N^(1/3)`. The threshold depends only on the already-fixed C and eta, not on the mark, W cell, or modulus.
5. Thus `A` is in the exact input range of `active_joint_W_mark_factors`, and `U` is in the exact query range of `exists_W_medium_numeric_threshold`. Instantiate `exists_actual_all16_medium_numeric_threshold` with this same U to obtain the four strict Medium numerical gates for every nonzero ALL16 presieved coefficient, with one threshold.

The four output gates are exactly:
```
a < U*x^(-sigma)
U^2*b*c^2 < x^(1-8*sigma)
N^(7/32)*U*a*b^5*c^2 < x^(2-15*sigma)
U^(23/16)*a*b^(73/16)*c^(39/16) < x^(2-15*sigma).
```
The W proof uses the actual three reserves above and the existing finite logarithmic conversion in `W_numeric_of_local_reserves`; it does not infer factorability from `|sigma(q)|≤1`.

### 2.3 Why the old scale-audit warning is not a blocker here

The 2026-12-10 `W_FACTOR_AUDIT_AND_MEDIUM_QUERY_SCALE_GAP` concerns the *old* `sameSigma` route. That theorem only supplies an external query A in `N^k≤A≤N^(1/3-k/2)`; its weakened global bounds do not alone imply the medium query lower endpoint. The new presieved W theorem is different: it accepts every `1≤A≤N^(1/3)` and supplies its own actual common-beta factors. V36 fixes A to `x^zeta`, so the medium query is exactly `U=x^(2*zeta)`. No claim is made that the old `sameSigma` query gap has been solved, and no old/new coefficient identification is permitted.

## 3. Exact remaining MediumAtom interface

The frozen `Part3DistributionTargets.lean` defines `MediumAtom`, `MediumAdmissible`, `UniformAuxiliarySW`, `RestrictedMediumTarget`, and `RestrictedMediumObligation` as *unproved propositions*, not axioms.

For the finite actual family `F : ι → MediumAtom`, each member must be bound to the same original coefficient, physical residue, full modulus and actual smooth chart. The actual `MediumAdmissible` input requires all of the following:

| Atom | Exact input | Single output |
|---|---|---|
| MA01 | actual selected HB chart, retained dyadic block and original W/ordinary mark | one fixed `MediumAtom` with its exact alpha interval, beta interval and three gamma factors |
| MA02 | actual row coefficient and exact factor product | `d.U,d.V,d.Q1,d.Q2,d.Q3,residue` with `scale=d.U*d.V`; no substitute physical square-root cutoff |
| MA03 | query choice §2 and actual local factor reserves | all four strict numerical gates, with the original physical modulus and residue `N^(7/32)` |
| MA04 | exact retained alpha support and actual rough tail | every prime dividing a nonzero alpha coefficient exceeds `scale^(1/(log log scale)^3)` |
| MA05 | exact beta coefficient from the original HB block | `‖beta(m)‖≤(m.divisors.card)^B` with fixed B |
| MA06 | exact three gamma factors and actual mark | each `‖gamma_j(q)‖≤1`; nonzero gamma is coprime to the actual residue |
| MA07 | actual alpha interval and rough coefficient | the full `UniformAuxiliarySW F C0`, with one C and threshold before all family members, k,q,b |
| MA08 | original common completed-variable construction | one common interval and one additive phase shared across every level; neither may depend on modulus or spectral height |
| MA09 | MA01–08 plus the analytic estimate in §4 | `RestrictedMediumTarget F` |
| MA10 | MA09 and finite original family partition | one common signed error constant and threshold for the complete ALL16 family |

The exact `MediumAdmissible` inequalities not already listed in the table must also be checked verbatim: `1≤U,V,Q1,Q2,Q3`; `exp(exp 1)<scale`; `c0*scale≤|residue|≤scale^(1+kappa)`; the three factor-size inequalities; alpha bounded by one; beta divisor growth; and all gamma coprimality/bounds. The four numerical gates alone are not full `MediumAdmissible`.

### 3.1 Auxiliary SW is a distinct obligation

`UniformAuxiliarySW` is the exact uniform estimate
```
‖auxSWError(k,q,b)‖
 ≤ C * U * (number_of_divisors(k))^C0 / (log scale)^A
```
for every `A>0), with C and x0 fixed before i,k,q,b. The existing `Part3RoughAuxiliarySW` work supplies k-removal and the large-q bound. The small-q base rough-one/Möbius estimate, including the actual Mellin twists on the same interval, is still a real input. Ordinary prime Siegel–Walfisz alone is not a replacement.

## 4. The signed Medium / F041 analytic proof, atomized

The required conclusion is exactly
```
‖signedError(d)‖ ≤ C * scale / (log scale)^A
```
where `signedError` is the *single final norm* of the triple `q1*q2*q3` sum with the original gamma signs retained. The proof order is:

| ID | Direct inputs | Single output |
|---|---|---|
| AN01 | MA01, original chart ownership | exact disjoint interval/role dictionary; no level-dependent interval |
| AN02 | MA08, actual smooth coefficients | common completed interval and common additive phase, including all retained levels |
| AN03 | exact finite Mobius and coprimality identities | one-long smooth discrepancy and its exact mean |
| AN04 | Poisson/Fourier inversion, primitive residue, Ramanujan identities | two-long periodization with axes cancellation and exact nonzero-frequency sum |
| AN05 | original Weil/Kloosterman input and frequency sum | nonzero Kloosterman contribution with the frozen uniform scale |
| AN06 | actual diagonal/principal Gram and fixed divisor moments | diagonal contribution plus collision and divisor-moment payments |
| AN07 | actual off-diagonal Gram, common phase and common interval | the genuine non-diagonal spectral saving required by F041 |
| AN08 | fixed mixed moments, dyadic ownership and actual beta support | absolute Fourier-tail and beta-truncation payments |
| AN09 | AN01–08 and MA07 | all signed branches summed with one log saving, yielding `RestrictedMediumTarget` |
| AN10 | AN09 for each fixed licensed family, finite common threshold | actual `UniformPrimeProductTarget` for the same `Q,rho,W` |

AN07 is the core F041 input. It must be proved for the original non-diagonal spectral family with the actual common completion; ordinary BV, a zero additive phase, a per-level phase, or a theorem with a different coefficient is not a substitute. AN03–08 are shared once across F086; do not duplicate the long-branch proof in each W cell. V31–V34 already specify the finite divisor moments, collision payments, two-long Poisson/Weil decomposition, fixed Fourier tail, beta truncation and smooth-wall payments; this section binds them to the exact `MediumAtom` family rather than treating their generic forms as a completed F043 theorem.

## 5. Actual count, VM/HB, density and centre chain

The selected presieved route has the following exact composition:

| ID | Direct inputs | Single output |
|---|---|---|
| CP01 | `jointMarks`, injective modulus and exact row coefficient | exact one-mark-per-modulus fibre and `jointSigma_eq_row` |
| CP02 | CP01 and original count identity | `original_joint_source_upper`, preserving fallback + density + signed AP − centre |
| CP03 | exact `jointPresievedSigma`, actual modulus support | same-coefficient `primeProductSignedError` identity |
| CP04 | existing proper-power identity and native trim | exact VM error = retained von Mangoldt error − proper-power correction |
| CP05 | exact dyadic HB partition and original coefficients | HB chart sum with no chart-count multiplier and no coefficient replacement |
| CP06 | AN10 on every genuinely licensed cell | signed PP error `O(N/log^3 N)) (or the exact stronger exponent required by the receiver) |
| CP07 | exact same-coefficient physical density and reciprocal/totient transport | `jointDensity` upper at the original required coefficient; sharp part must retain K0 or prove an exact recost |
| CP08 | existing exact centre supplier and CP01 | centre term paid once for the same coefficient |
| CP09 | original switched fallback and its own density/error receiver | fallback paid once, without treating it as an ordinary mark |
| CP10 | CP02–09 and original numerical budget | frozen U10+U11 terminal inequality |

The 2026-12-10 VM/HB work has strict local evidence for some finite identities, but CP06 and the complete density/fallback chain are not closed. The new `jointPresievedSigma` density is not the old `sigma` density; the required same-coefficient comparison is CP07.

## 6. H248 / n48 numerical receiver and source geometry

The V19 H248 closed-cell table and its 24-round finite recurrence, the V22 n48 directed row aggregate, and the V25 seed numeric witness remain numerical inputs only. They do not prove CP06 or CP07.

The source geometry work in V35 remains in force:
- n48 old four marks and canonical sorted suffix, including the unit suffix, are bound to the actual joint carrier;
- WSeed/BH, W1 and W2 use their actual original physical level, parent history, ceiling and append order;
- affine switched walls, repeated-slot/coprime payments and the unit contribution are paid with their correct count direction;
- W1/W2 template geometry is not a proof that every recursively unrolled actual occurrence is admitted.

| ID | Direct inputs | Single output |
|---|---|---|
| HG01 | V19 closed-cell array and actual H248 bank | exact fixed-anchor upper/lower cell lookup with tie/clamp conventions |
| HG02 | actual seed carrier and common-beta factor | actual seed count admission; no reuse of a numerical J recurrence as a count theorem |
| HG03 | V22 row owner, V23 fixed anchor, V35 n48 dictionary | exact half-open row partition and chosen directed upper for every row |
| HG04 | V27/V28 strip bounds and actual source masks | actual boundary, repeated-slot and unit payments with correct sign |
| HG05 | HG01–04 and CP06/07 | original H248/n48 count integrated against the same actual coefficient family |

V35's affine source dictionary closes the n48 and initial WSeed templates, not the full recursively expanded action graph. The remaining actual W1/W2/BH occurrence binding belongs in HG05/MA01, and must retain the original 70 W1 cells, 36 W2 banks, all selected occurrences, inherited ceilings and overflow branches.

## 7. Current evidence status (do not promote candidates to root acceptance)

The 2026-12-10 checkpoint files on this branch report:

- `WActualAllPrimeProfiles.actual_all_prime_profile_product`: isolated compile, axiom audit, direct dependency audit and kernel pass; full independent restore replay was not reported, and no production ancestor closure.
- `WActualPrefixProfileBinding.actual_prefix_profile_product` and `WPrimeLogProfile.reciprocalLog_smooth/eq`: isolated compile/axiom/direct/kernel passes. They cover the actual four-prefix profile and reciprocal-log profile, not the full original HB tuple carrier, complete trim, mixed derivative budget or signed PP.
- `ActualHBSelectedMediumRole.selected_medium_role_interval`: isolated compile, axiom/direct/kernel pass. It identifies the selected retained block, role length, dyadic block and three coefficient/interval identities. Profile normalization, tensor separation, common z, variation and consumer integration remain open.
- `P5ZU1011SameRhoWCompleteScaleFactors.exists_sameSigma_W_local_factors_threshold`: 4/4 direct edges and kernel pass in its local workspace. This is the old-`sigma` route and retains the separate query-scale gap; it is not evidence for the new presieved coefficient.
- `P5OriginalJointPresievedProperPowerIdentity`, `P5OriginalJointCommonBetaEndpointBudget`, `P5OriginalJointPresievedVM`, and the presieved HB aggregate have local compile/kernel evidence in the 2026-12-10 archives. The rank/HB count audit was still running in the latest checkpoint; do not report it as accepted.
- `P5OriginalJointPresievedWFactors`, `P5OriginalJointPresievedWMediumNumericGates`, `P5OriginalAllSixteenPresievedMediumNumericGates` and the joint presieved compiler remain source-only/uncompiled in the checked repository state. V36's U choice is a proof-design instantiation, not a build receipt.
- No new F086 terminal, frozen formula closure or public release is recorded.

## 8. Final dependency order and stop condition

1. Freeze `jointPresievedSigma` as the sole F086 coefficient; audit every consumer for exact same coefficient.
2. Bind actual ALL16 factor and medium numeric source; instantiate `U=x^(2*zeta)` (no old-`sigma` query route).
3. Finish MA01–08: actual HB atomization, roughness, coefficient bounds, gamma coprimality and common-interval auxiliary SW.
4. Prove AN03–10, with AN07/F041 non-diagonal spectral saving as the core analytic input.
5. Complete CP06 signed PP, CP07 same-coefficient density, CP08 centre and CP09 fallback.
6. Complete HG01–05 with actual recursively expanded W1/W2/BH source binding.
7. Combine CP and HG into the frozen terminal and only then begin F086 root formalization/acceptance.

**F086 remains DESIGN_OPEN / construction LOCKED.** The design now resolves the W medium query scale for the canonical presieved route and exposes the exact remaining analytic and terminal obligations. It does not claim that F041, F043, the actual signed PP, density, or the F086 terminal has been proved. No new axiom, `sorry`, `admit`, `native_decide`, or `unsafe` is authorized.
