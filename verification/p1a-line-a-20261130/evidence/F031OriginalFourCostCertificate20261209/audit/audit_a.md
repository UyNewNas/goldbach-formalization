# F031 base-cost reuse audit (read-only)

Date: 2026-12-09, Asia/Shanghai. Branch: `codex/p1a-line-a-20261130`.
Baseline and all source reads: `aeb159bad4f4db2824344c70b56a11de919b8362`.
Repository: `/workspace/scratch/26b31f583672/a-repo`.

## Conclusion and narrow next adapter

The other three actual F031 costs are already supplied without additional numerical hypotheses. The accepted consumer is
`ImbalancedChen.P4AAll22ActualCompactPositiveBindingSourceOnly.actualPositiveFour_le_certified_costs_add_actual_compact`:

```lean
actualPositiveFour ≤
  (2000 / 299 + 7179974843999672947 / 2^73 +
    319683857488126290909150567 / 2^111 : ℝ) + actualCompactThird
```

`actualCompactThird` is definitionally `OriginalThirdFiniteReserveSourceOnly.originalCompactThirdCorrection`.
`actualPositiveFour` is the literal `4 / thirdPrefixTheta + actualFirstIntegral + actualCompactThird + actualOriginalThirdTail`.
The same accepted file proves
`actualPositiveFour_eq_original_root_add_third`, identifying this with
`P4ASameRhoCompact.originalOrdinaryRoot + actualExtendedThirdIdealFunctional`.
The original tail is included exactly once.

The smallest useful new module can import this accepted consumer and the new
`P4AOriginalCompactCertificateConsumer`, then compose their inequalities.
Use `originalCompactThird_le_original_certificate`, whose sharper mixed Q80 numerator is
`144431295236735014372135`, and compare it with the old compact slot numerator
`144590669409566793572719`. Their exact positive difference is
`159374172831779200584`. This comparison requires only small integer arithmetic.
Do not derive the old Q80 slot from the slightly looser decimal compact endpoint.

The existing `P2OriginalCertificateBudget.baseUpper_sum_F031` already gives the exact four-slot sum
`5285728388805867881866768249097336653 / 776248380350956730465309201218404352`.
`baseUpper_readable_bound_F031` already gives its strict upper bound
`680932614173843 / 10^14`. `P2OriginalCertificateBudgetAssembly` is already a direct import
of `P2OriginalFirstIntegralEndpoint`; an additional arithmetic framework is unnecessary.
These scalar theorems alone make no actual-integral claim.

The new composition must keep the same four finite certificate premises visible:

1. `hSource : rows.map Row.rect = (fixedRows.drop 18).map toRect` (complete canonical Rects).
2. `hGeometry : ∀ row ∈ rows, GeometryOK row`.
3. `hNumeric : ∀ row ∈ rows, NumericOK row`.
4. `hSum : (rows.map Row.upper).sum = originalRemainderUpper`.

`originalRemainderUpper = 144428569432343675334761`.
No concrete Lean rows list has been instantiated and none of these premises is discharged by the Python manifest.
The prefix18 is preserved. The resulting four-cost endpoint remains conditional.

## Exact three-cost suppliers

| Cost | Current source and declaration | Exact endpoint and premises | Acceptance evidence |
|---|---|---|---|
| `4 / thirdPrefixTheta` | `ImbalancedChen/P4AAll22OriginalKLedger.lean`, namespace `P4AAll22OriginalKLedger20261024zSourceOnly`, theorem `ordinary_root_normalization` | Equality to `2000 / 299`; no arguments or numerical premise | Consumed in the strict/kernel-accepted actual four-cost theorem recorded in `F031ActualRootSplit/receipt.json` |
| Actual first integral | `ImbalancedChen/P4AActualFirstIntegralSelectedK.lean`, namespace `P4AActualFirstIntegralSelectedK`, theorem `actual_first_integral_le_original_slot` | `actualFirstIntegral ≤ 7179974843999672947 / 2^73`; no arguments | Same accepted actual consumer; direct first-integral endpoint is explicitly included in the root-split axiom audit |
| Underlying first-integral endpoint | `ImbalancedChen/P2OriginalFirstIntegralEndpoint.lean`, namespace `P2OriginalFirstIntegralEndpointSourceOnly`, theorem `originalFirstIntegral_le_selected` | `originalFirstIntegral ≤ (selectedUpperQ : ℝ)`, `selectedUpperQ = 7179974843999672947 / 9444732965739290427392`; no numerical hypothesis | batch86 normal/kernel exit 0 and matching AFTER_KERNEL source/object pins; root-split audit also names this root |
| Actual manuscript tail | `ImbalancedChen/P4AAll22OriginalKLedger.lean`, theorem `actualOriginalThirdTail_le`; underlying `ImbalancedChen/Part4ActualThirdTailBound.lean`, namespace `OriginalThirdTailActualIdealSourceOnly`, theorem `original_manuscript_tail_integral_le_Tnew` | Actual integral over `actualExtendedThirdManuscriptTailRegion 0 (1 / 100)` of `actualExtendedThirdOrderedKernel 0`; upper `319683857488126290909150567 / 2^111`; no final-integral or numerical hypothesis | `P2CompleteThirdTailIntegral/VALIDATION_SUMMARY.json`: tail module strict exit 0, 10.387 s; independent kernel exit 0, 7.870 s. Same tail object is in current98 imports |

`P4AAll22AdditionalActualSuppliers.actualFirstIntegral` is definitionally
`P2FirstIntegralSeriesSourceOnly.originalFirstIntegral`. The literal endpoint theorem in
`P2OriginalFirstIntegralEndpoint` bounds

```text
(4 / (299 / 500)) * integral[s=2 .. ((299 / 500)/(19 / 96)-1)] log(s-1)/s
```

at the exact selected endpoint. The normalization, original rho, domain, and factor4 are retained.
The endpoint theorem uses the polynomial enclosure and its finite rational comparison,
not a supplied bound on the actual integral.

`ImbalancedChen/P4ACompactBaselineLimit.lean` defines
`P4ASameRhoCompact.originalOrdinaryRoot` as the actual expression
`(2 * exp(-eulerMascheroniConstant) / thirdPrefixRho) *
 suzukiContinuousUpperFactor (thirdPrefixTheta / thirdPrefixRho)`.
The accepted ordinary-root dictionary identifies it with `4 / thirdPrefixTheta + actualFirstIntegral`.

## Source identity and accepted root receipt

`verification/p1a-line-a-20261130/evidence/F031ActualRootSplit/receipt.json` records
strict compilation and independent kernel PASS for the four modules below whose object pins are available.
All four current source SHA256 values were read from `git show HEAD:...` and matched that receipt exactly.
The receipt uses Lean `leanprover/lean4:v4.33.0-rc1`, mathlib
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, and reused compatible historical objects.
Its audit exit was 0, elapsed 19.92899179458618 s, peak memory 6774554624 bytes;
reported axioms are only `propext`, `Classical.choice`, `Quot.sound`.
The `SOURCEONLY / UNCOMPILED` header in the old source predates this accepted receipt.

The root-split receipt is component acceptance, not a clean whole-branch build or final proof-root closure.
Its old remainder text mentions the historical 2000021-leaf route; that text is not the new original11290 certificate interface.

## Nine historical recovery targets: exact source imports and object pins

Every module below has prefix `ImbalancedChen.`; each source is `ImbalancedChen/<module>.lean`.
Mathlib imports are written explicitly. These are direct imports only, not a full rebuild plan.

### P4ACompactBaselineLimit

- Source: 6458 bytes; SHA256 `b920192e52b7effe47020e333a9301ef84db6a369a9b0df45551cec3572cc2e4`.
- Direct imports: `ImbalancedChen.P4ASameRhoCompact`, `ImbalancedChen.RosserContinuousSourceUniformity`.
- Historical object: `fe42ca536e0517459cfed3676375ae1201112091380d1156ad9323863e13b5ce` (F031ActualRootSplit; normal/kernel PASS)

### P4AOrdinaryRootFirstIntegral

- Source: 5151 bytes; SHA256 `ad269c990ae9791b35965a52cd660155f11336faec69127859add28b887ff7a2`.
- Direct imports: `ImbalancedChen.P4ACompactBaselineLimit`, `ImbalancedChen.P2FirstIntegralSeries`, `ImbalancedChen.ActualThirdOriginalLocalCurvature`.
- Historical object: `a06125a06a6cde4fd69d5c4156088a725d0fac9490c4a2fb091fc12674adf280` (F031ActualRootSplit; normal/kernel PASS)

### P4AOrdinaryRootAll22Dictionary

- Source: 1855 bytes; SHA256 `4bc9be56041ae14de685f8bd21cc66f4815dabe0cd70cd4d81c0cad7c714a3d0`.
- Direct imports: `ImbalancedChen.P4AOrdinaryRootFirstIntegral`, `ImbalancedChen.P4AAll22AdditionalActualSuppliers`.
- Historical object: `2ffbeae00a96aba160881191d420809c7bd888fd48a7572ea4d3d36e4d39f26f` (F031ActualRootSplit; normal/kernel PASS)

### P4AActualFirstIntegralSelectedK

- Source: 2189 bytes; SHA256 `c643e0f01e1761843edc94b7d2c1f2b0ec10d7473c855138d69cc54c11578aaf`.
- Direct imports: `ImbalancedChen.P4AAll22AdditionalActualSuppliers`, `ImbalancedChen.P2OriginalFirstIntegralEndpoint`.
- Historical object: No separately identified downloadable object/pin in the bounded existing recovery evidence.

### P4AAll22ActualCompactPositiveBinding

- Source: 5587 bytes; SHA256 `2f6fdd1f42f6892adc7031524cfad2221667848404f0f93c019978cb8bf5874f`.
- Direct imports: `ImbalancedChen.P4AOrdinaryRootAll22Dictionary`, `ImbalancedChen.Part4ActualThirdFiniteDensityReserve`, `ImbalancedChen.P4AActualFirstIntegralSelectedK`.
- Historical object: `10bf5a44a8c5ec2518aee63c129e2834d766b07c25d647f444d3c85a029ae360` (F031ActualRootSplit; normal/kernel PASS)

### P4ASameRhoCompact

- Source: 12310 bytes; SHA256 `005543ffd7d3c4ecc2849b817ae99000bdb7ab662df8cbca87b0d4b84d62013c`.
- Direct imports: `ImbalancedChen.ActualExtendedThirdCompactSignedDensityLimit`, `ImbalancedChen.ActualRosserUpperGeneralLimit`, `ImbalancedChen.ActualUpperCountingInputs`, `ImbalancedChen.ActualFirstExitDensityProjection`.
- Historical object: No separately identified downloadable object/pin in the bounded existing recovery evidence.

### P2FirstIntegralSeries

- Source: 10030 bytes; SHA256 `e60dfa8e5e76d8c335b09f531b199dea4cb56b1d9b348a6555f3380e5bf5f941`.
- Direct imports: `ImbalancedChen.ActualThirdOriginalPositive256Log`, `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`, `Mathlib.Tactic`.
- Historical object: `ce37013bbaf046e53325893d093fb896c4470b93073cc6a1ddc7de97e300e325` (batch54 AFTER_KERNEL; 405296 bytes)

### P4AAll22AdditionalActualSuppliers

- Source: 9020 bytes; SHA256 `a37e856d10f63fbaac5316d59278d39523522907e4a1a517f4f9664564dd6e17`.
- Direct imports: `ImbalancedChen.P4AAll22OriginalKLedger`, `ImbalancedChen.P2FirstIntegralSeries`, `ImbalancedChen.ActualSelectedPrefixOwnCubeIntegral`.
- Historical object: No separately identified downloadable object/pin in the bounded existing recovery evidence.

### P2OriginalFirstIntegralEndpoint

- Source: 3679 bytes; SHA256 `80e2e221cee1d16a68b6864114fcd57bb186773d91ba4304fe3e1d084470a1ec`.
- Direct imports: `ImbalancedChen.P2FirstIntegralPolynomialEnclosure`, `ImbalancedChen.P2OriginalCertificateBudgetAssembly`, `Mathlib.Tactic`.
- Historical object: `f51b8284da4d6cf872d1e6916466fe4ca9f10c4258cdeaf50c56c39c79ed2d25` (batch86 AFTER_KERNEL; 1907704 bytes)

## Direct boundary beyond those nine

The nine modules have 12 distinct non-nine direct project imports. Only these two are in
`F031OriginalPythonCertificateAcceptance20261209/IMPORT_IDENTITY.json` (current98):

| Module | Current accepted object SHA256 | Recorded resolved path |
|---|---|---|
| `ActualThirdOriginalLocalCurvature` | `a00d71b836ab3b31a6a48f60c9fd456fc5b036806732cbde400f7d2b843ffd38` | `/workspace/f031-primitive-2d-soundness-20261206/lib/ImbalancedChen/ActualThirdOriginalLocalCurvature.olean` |
| `Part4ActualThirdFiniteDensityReserve` | `4aeb621c453268ea501c6644749e48325b7a17c9bf3a204cf5c2da0fc8a8ced5` | `/workspace/g19-runtime/lib/ImbalancedChen/Part4ActualThirdFiniteDensityReserve.olean` |

The other ten, absent from that particular98 manifest, are:

| Importing historical target | Additional direct boundary |
|---|---|
| `P4ASameRhoCompact` | `ActualExtendedThirdCompactSignedDensityLimit`, `ActualRosserUpperGeneralLimit`, `ActualUpperCountingInputs`, `ActualFirstExitDensityProjection` |
| `P2FirstIntegralSeries` | `ActualThirdOriginalPositive256Log` |
| `P4AAll22AdditionalActualSuppliers` | `P4AAll22OriginalKLedger`, `ActualSelectedPrefixOwnCubeIntegral` |
| `P2OriginalFirstIntegralEndpoint` | `P2FirstIntegralPolynomialEnclosure`, `P2OriginalCertificateBudgetAssembly` |
| `P4ACompactBaselineLimit` | `RosserContinuousSourceUniformity` |

The old frontier already found `RosserContinuousSourceUniformity.olean` at
`/workspace/g19-runtime/lib/ImbalancedChen/`, 180656 bytes, SHA256
`b4ecae23a966ccfabea1e27d16f70917a1154cdad5751751ffea9f418e5d7962`.
This audit reused that observation and did not probe any cloud environment.
Absence from current98 is not evidence of absence from Slava's other caches.
Restoring the nine target objects still requires compatible direct and transitive dependencies.
It is therefore inaccurate to promise that rebuilding nine short wrappers alone completes integration.

The first-integral path's finite enclosure arithmetic is distinct from the deferred large Q80 tables.
However `P2OriginalCertificateBudgetAssembly` imports `ActualUpperDensityAssembly`, and
`P4AAll22OriginalKLedger` imports `CurrentUpperEighteenBudget`,
`Certificates.AboveMuSecondCoarse`, `Part4ActualThirdFiniteDensityReserve`, and
`ActualUpperDensityAssembly`. These are import requirements, not authorization to work on other formulae.

For the tail already in current98:
`Part4ActualThirdTailBound.olean` is 5511920 bytes, SHA256
`9bf6dae68ea4a55a95a7cba6b7b5609436c4a8f3d84f431f87a0ca6df47caa7a`,
resolved at `/workspace/f031-leaf0-d10-20261207.tb_agy7c/lib/ImbalancedChen/Part4ActualThirdTailBound.olean`.
Its current source SHA256 `bb7943ebff001e46ca5a61402d6fd3c5c28ca18100520b10446ce053f6140802`
exactly matches the accepted tail receipt.

## Archive and cost interpretation

The prior bounded recovery notes are retained without repeating cloud/archive scans:

- `F031Prefix6D10Acceptance20261208/FOUR_COST_FRONTIER.md` identifies nine unresolved target locations and exact known pins.
- `F031Prefix9D10Acceptance20261208/FOUR_COST_RECOVERY.md` reports no new recovered objects and no new compilation. Its examined small G19 source manifest had no entries for those nine; the large release archive was not downloaded. It does not establish global absence.
- `docs/verification/20261123-blue-compilation/member-repair-batch54/P2FirstIntegralSeries-AFTER_KERNEL.json` and batch86's matching endpoint JSON record object identities, not binary payloads.
- `docs/p1/20261124/batch10-repairs/p4p5/MANIFEST.json` records the current `P4ASameRhoCompact` source hash as a SOURCE_ONLY_UNCOMPILED repair. Its `.log` is the earlier failing source, not a new failure or a usable compiled archive. Later root-split receipt supplies the accepted consumer evidence.

Historical measured normal/kernel times with their already available compatible imports:

| Module | Normal | Independent kernel | Meaning |
|---|---:|---:|---|
| `P2FirstIntegralSeries` | 9.7861599880016 s | 8.286620419999963 s | batch54, both exit0; not fresh closure rebuilding cost |
| `P2OriginalFirstIntegralEndpoint` | 20.727973173001374 s | 11.26811497000017 s | batch86, both exit0; not fresh closure rebuilding cost |

For those two modules the current source hashes exactly match AFTER_KERNEL records.
The root-split consumer historical workspace was `/workspace/p1a-f031-root-split-20261202`,
with compatible imports through `p1a-f036-exact-margin-20261202` and
`p1a-f033-complete-tail-20261202`. Prior Slava path checks did not find these old directories.
No currently downloadable complete object archive for the missing targets has been established by this audit.
The cost of recovering an actual compatible object set remains an engineering question;
the mathematics of the proposed composition is a small inequality adapter.

## Reuse boundaries

Avoid importing `P4AOriginalFourPositiveEndpoints` merely to reuse its four-positive wrapper:
it imports the historical `P2OriginalCompactWholeFunctionalEndpoint` path and calls the old
`original_compact_le_historical_upper`, reviving the deferred full old-forest certificate.
Likewise its downstream `P4AActualFinitePositiveEndpoint` carries that dependency.
Use the accepted actual-positive consumer and the current original-certificate consumer directly.

No gain, reserve, finite-policy, lower-bound, B/C, or G19 task is required for the F031 four-cost adapter.
The existing reserve labels and actual tail are left intact. In particular no extra reserve should
be added to the pure four-cost expression and the tail must not be charged a second time.
The ordinary-root identity, analytic suppliers, and current conditional compact supplier are retained
as actual proof dependencies, not restated as numerical hypotheses.

This audit ran only bounded repository/source/receipt reads and source hashing. No numerical table,
Lean compilation, kernel replay, queue operation, remote probe, publication, or repository edit ran.
The sole new artifact is this scratch note. New closed formulas:0; new accepted numerical rows:0.
