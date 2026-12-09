# B continuation: bounded S08 fallback review

Date: 2026-12-09 (Asia/Shanghai).

Active baseline supplied and checked by the parent: `235fefcc2d50d7fd536f92e18cf7e179d010798d`, branch `codex/line-b-m001-actual-s1-20261201`, 905 production entries. Scope remains B / S1 b=3/4 / original shared F041-F043. The H cutoff and H full-label trace increments are accepted and are not reviewed as unpaid work here.

## Decision

**REJECT_AS_NEXT_LEAN_TARGET / no new necessary premise removed.** The bounded sources provide the existing actual test, jets and Fourier budget, but no accepted raw uniform transform-estimate entry point that yields the original `ClassicalInputs.test`. The existing S08 audit already completes the source-level low/high application calculation. Repeating the partition, scalar absorption or centre extension as a conditional wrapper would not remove the missing actual input. Re-proving the BHM/Drappeau Bessel estimates would enter the registered external-body scope and is not authorized.

This is a bounded conclusion about the four sources below and the existing audit, not a repository-wide nonexistence claim. No new production source, theorem, compile, kernel run, external assumption or certificate was created.

## Exact consumer and remaining proposition

The original consumer is
`ImbalancedChen.Part3.M001.F041Drappeau20261203.f041RestrictedMedium_of_classical_spectral_inputs`.
It directly uses `(hClassical.test z opp l hY₀ v).1 hv` and `.2 hv` for the ordinary spectral low and high bounds. The same `Creg : ℝ≥0` is selected before all `z`, `opp`, `l`, `Y₀ > 0` and `v`.

Writing `T = |regularHeight (t z) (k z) v|`, `W = 1 + |(l 0 : ℝ)|` and `regularBase Y₀ = max 1 (2 * Y₀)`, the remaining original Lean input is the conjunction

* `T ≤ regularBase Y₀ → ‖multiplier … v‖ ≤ Creg * W^J₀ * (1 + |log Y₀|)/(1 + Y₀)`;
* `regularBase Y₀ ≤ T → ‖multiplier … v‖ ≤ Creg * W^J₀ * (1/(T^2 * sqrt T) + Y₀/T^3)`.

The field applies to all Maass, holomorphic and continuous branches with the existing transforms and normalizations. Choosing a new constant after fixing the test, scale or spectral point does not supply this field.

## Already paid source inference

`b-advance/ORDINARY_TEST_REUSE_AUDIT.md`, sections 9-10, already records:

1. Fixed four-jet normalization `M₄ = 1 + Σ(j=0..4) testJetConstant j`, yielding the original low bound and the `Y ≥ 1/2` high bound from the registered Drappeau estimate.
2. The bounded-log comparison for `1/64 ≤ Y < 1/2`.
3. For `0 < Y < 1/64`, the original BHM input with `Z = 2W`, decay exponent `p = 2`, and a fixed 17-piece partition into supported tests at scales `X_j = c_j Y`. All thresholds `T ≥ max(2X_j,1)` are paid. The conservative coefficient is `4352 C_B W²`.
4. The generic holomorphic `k = 0` edge uses a fixed order-zero J-kernel bound and the support-ratio integral `log 256`; `k = 1` has height zero and no high branch.
5. A single constant
   `1 + 2 C_D M₄ + 8 C_D M₄ + 2 C_D M₄(1 + log 64) + 4352 C_B + K₀`
   is chosen before all actual parameters, giving mode exponent `J₀ = 4` at the source-application level.

The audit labels this correctly as `SOURCE_DERIVATION_COMPLETE / NOT_LEAN_ACCEPTED`. There is no newly discovered small-scale logarithm issue to reopen. The constants `C_D` and `C_B` above refer to the already registered external estimates; the audit is not a Lean proof term for them.

## Bounded source inspection

Four production-source contents were inspected (headers and selected declarations count as the same source). These are local byte identities, not a claim of newly compiling them:

| Source | Local Git blob | Finding |
|---|---|---|
| `b-review/ImbalancedChen/P3BM001ActualMediumClassicalSpectralReturn.lean` | `3176576378d6e4c145794a96984889b78229c589` | Exact unchanged eight-field contract and real consumer; blob agrees with the parent's current-tree contract identity. |
| `b-advance/s08-review/Part3OriginalFullModulusTestJets.lean` | `ae2ca6dea93aef5ff94d51ce26152c42b3813c84` | Existing `spectralTest_jet_bound`, strict support, all endpoint jets and weighted mode budget; fixed constants precede `ell,Y`. |
| `b-advance/s08-review/P3BM001ActualCuspTestBudget.lean` | `26948be8bad0fab037d574d5d95f595531cbc7fb` | Existing `f041ActualCuspTests_admissible_and_budget`; actual occupied carriers have positive scale, smooth compact tests and uniform Fourier-weighted finite-order budget. It contains no transform low/high estimate. |
| `b-advance/s08-review/Part3OriginalPositiveTestResidual.lean` | `21800ff5f08e86bc9921d8b9ef8d7fc457dbed88` | Defines the original odd-Bessel residual; does not supply the missing quantitative regular-transform field. |

The existing audit additionally explains why fixed-test decay, a fixed spectral-window J bound and fixed-test holomorphic factorial decay have the wrong constant quantifier order. Their source bodies were not reread in this bounded review.

## Cost/admission comparison

| Route | Actual missing-premise reduction | Decision |
|---|---|---|
| Reuse existing `spectralTest` support/jets/central extension | Already paid; remains the correct future application data | Preserve and reuse |
| Add a low/high or centre wrapper assuming the needed uniform transform inequality | None without an accepted raw input supplier | Reject duplicate/conditional scaffolding |
| Formalize BHM/Drappeau transform estimates themselves | External theorem bodies; changes authorized proof scope | Reject |
| Use a genuine compatible accepted raw transform theorem, if later identified | Could pay the actual `test` field using the existing derivation | Admissible only after an exact supplier is located and verified |

No dependency rebuilding is justified by this fallback audit. New verified ancestors, finite coverage, complete original F formulas and S1 roots: all **0**. The parent's packet integration candidate should be assessed on its own actual consumer and source premises; this report does not add an S08 branch to the work plan.

