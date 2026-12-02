# Original fourth admitted residual: arithmetic replacement

Base: `0f0536590140bab04368d7d1e28ade49297f0595` on
`codex/p1a-line-a-20261130`. Pinned Lean `v4.33.0-rc1`, Mathlib
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.

## Locked mathematical target

This is a local supplier for F026 (`sv:even-gain`, rank four) on the path
to F037 (`eq:current-upper-density`). The frozen 1106 sieve appendix,
lines 110–128, changes the fourth cap only after preserving the original
third admission and expresses the saving through the difference of the two
actual upper residual densities. The complete F026 formula fixes the factor
4 and the double occurrence of the fourth reciprocal coordinate. The local
replacement proved here keeps the residual-density normalization described
below; it does not complete that final manuscript coefficient calculation.

The new declarations concern the fixed positive trim of the original
first 1,500 archived records. They keep the full original fourth producer
row bank and its original admission predicate in the maximum; the new
cap is not replaced by a single-row endpoint.

## New exact suppliers

All names below are in
`ImbalancedChen.P1OriginalFourthAdmittedHistoricalMesh`.

- `exists_first1500_actual_residual_approximation`: after one cofinal
  historical refinement, every positive error has one target threshold
  preceding all subsequent even targets, covering caps, rough cutoffs,
  and prime tuples on the trim. Each such tuple is admitted by the actual
  original policy, and its literal normalized old-minus-new residual is
  within that error of `archiveSuzukiKernel * ∏ i, t i`.
- `exists_first1500_actual_trimmed_residual_sum_error`: on the same fixed
  refinement, the actual admitted fourth carrier restricted by the trim
  eventually equals `first1500TrimPrimeTuples`. The difference between
  `first1500TrimResidualSum` and `first1500TrimSuzukiSum` tends to zero
  along positive even targets. Enumeration caps and rough cutoffs may
  depend on the target, under the stated eventual bounds.

The normalization is already present in `literalTupleResidualDifference`:
multiply the difference of the two actual PLUS densities by
`Real.log N / singularSeries N` exactly once. The archived kernel already
contains `∏ i, 1 / t i`, so its corresponding prime test is the kernel
multiplied by `∏ i, t i`. The arithmetic weight remains exactly
`∏ i, 1 / (p i - 1)`. In the compact Rosser estimate and the archived kernel,
the common profile prefactor is `2 * exp(-EulerGamma)`.

## Reused mathematical suppliers

The actual seed and raised level come from
`exists_first1500_original_fourth_prime_source`; their residual ratios
are in `[1 + cubeMargin / 2, 5]` by
`exists_first1500_actual_refined_residual_bounds`. The compact image of
`[3/200,19/96] × [1+cubeMargin/2,5]` under `(u,s) ↦ (s*u,u)` lies strictly
inside the legal upper residual domain. Apply
`ImbalancedChen.exists_actualSmallRosserPlusDensity_quotient_compact_normalized_threshold`
once with half the requested error and use the resulting uniform
threshold for both actual levels.

For the weighted sum, original row geometry gives `t i ≥ 3/200` on the
trim. The exact filtered carrier is therefore contained in the positive
prime box `[3/200,19/96)^4`, whose weight is eventually bounded using
`ImbalancedChen.tendsto_actualPrimeBoxMass` and
`ImbalancedChen.exists_eventually_bounded_mass_of_tendsto`. The existing
`ImbalancedChen.tendsto_nonneg_weighted_sum_sub_zero_of_uniform` then pays
the arithmetic replacement error. No mass bound at lower exponent zero
is used.

## Verification and acceptance boundary

Final status: **COMPILED + DEPENDENCY_AUDITED** for the recorded component;
independent kernel replay: **PASS**. The final records bind 11 strict
source compilations and 11 independent `leanchecker --verbose` replays:
the two new modules, five immediate historical suppliers, and four reused
arithmetic/transport suppliers. All nine distinct direct project imports
of the two new modules have producer bindings recorded in `context.json`.

The old `PREPARED_NO_LEAN_EXECUTED` import snapshots are retained only as
historical source/object observations. The four reused suppliers were
rebuilt from current source; all four regenerated object hashes differ
from the old prepared objects. Final compilation, declaration auditing,
and independent replay use the regenerated objects. No supplier source
was changed for this verification.

The machine-readable receipt and logs in this directory are the authority
for compilation, independent replay, source/object hashes, and declaration
audits. `ModuleAudit.lean` inventories all 13 owned kernel declarations of
the two new modules, including private and generated kernel declarations.
It rejects unsafe declarations and direct axioms in those modules, checks
their full transitive axiom sets against `propext`, `Classical.choice`, and
`Quot.sound`, and walks the actual project-level dependency closure of both
new theorem roots. It does not inventory IR/codegen-only declarations.

The two actual project closures contain 1,094 and 1,105 declarations. Their
non-project boundaries are recorded separately. The audit requires the
actual historical prime source, the actual residual bounds, the compact
Rosser estimate, and the full original row bank to occur in both closures;
the sum theorem additionally requires the proved pointwise supplier and
the positive prime-box mass and weighted-transfer suppliers.

This is a component verification in the recorded compatible cache
environment. It does not certify a clean build of the entire branch or
the closure rooted at `hUpper`, `hLower`, or the main theorem.

Whole locked formulas newly closed: **0**. New numerical archive rows
certified: **0**. F026 and F037 remain open as complete manuscript claims.

## Next exact mathematical obligation

For the same fixed qualifying mesh `m`, prove the concrete limit

```lean
Tendsto (fun N => first1500TrimSuzukiSum δ e chi m N) atTop
  (𝓝 (∫ t in supportTrim δ (originalFourthWireRows.take 1500),
    archiveSuzukiKernel e (exponent e chi m (prefix3 t)) t))
```

Existing source `P1OriginalVariableFourthEligibilityPartition` supplies
`tendsto_test_source_wallAtom` for a finite mixed-affine base set, preserving
the entire original row maximum through its eligibility atoms. The next
application must decompose and recombine the original trims, actual
historical half-open cells, and those atoms. Its older import closure
must be verified before reuse. Measurability or integrability alone does
not prove this discrete prime-test limit.

The omitted arithmetic complement is signed. No sign or negligible-tail
claim for that complement follows from the current local result. Complete
G1 geometry/numerical certificates, the actual ideal sixth-layer All22
endpoint, and factorization/signed PP for the final common coefficient
remain separate obligations.
