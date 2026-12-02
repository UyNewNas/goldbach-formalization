# Independent review: actual upper terminal with an explicit density constant

## Result and scope

**PASS — no blocking mathematical, coefficient-identity, or quantifier issue
found in the five reviewed source versions.**

This was an independent read-only source/type/proof review against
`b4_phase1/baseline`. It did not submit compiler jobs or claim new kernel
verification. The parent owns compilation, axiom inspection, replay and
the final source-byte comparison. No source file was changed by this
review.

| Edited source | Reviewed SHA256 |
|---|---|
| P3BSmoothOuterBudget.lean | `4fb2bd5ebca62aece774aaadeab3057df5c056eea92b6322c064dcca4edff2a2` |
| P3BUpperWallTerminal.lean | `306916fa44180446b209441128b186071213e7189685248bdde0b7b1dbc24130` |
| P3BWallPaidTerminal.lean | `12a7a195dcadc6561674cd8c076b3cbf2dd074c872d46749274c887db60d4f58` |
| P3BProjectedUpperTerminal.lean | `909beee3dbe1c2eda5034ece7958426d6331b9dc461f399c03791a0ff4e2ab19` |
| P3BActualRetainedModeUpperTerminal.lean | `7196b2bf5e71dc9a68f788262beb3edc3d0464bb34e68a2397b87917d61f267c` |

## 1. The changed parameter is exactly the density coefficient

Each new theorem adds `{densityConstant : R}` and the single positivity
premise `hDensityConstant : 0 < densityConstant`. The occurrences formerly
hardcoded to `currentK` are the coefficient in the existing physical
density estimate, the resulting main-term coefficient, and the final
tolerance budget. The proof uses no special numerical property of
`currentK` beyond its positivity.

The physical objects remain literally the existing
`attachedUpperModuli`, `attachedUpperCoefficient`, `physicalDensitySum`,
`primeProductSignedError`, and `RealB` objects. In the actual compact
consumer, the retained family is still
`actualExtendedThirdCompactUpperPolicy ... P false`, with the original
`roughPrimeCap`, `thirdPrefixRho`, chart bank, order, occupied block pair,
and `modeBlockMass`. No surrogate rho, policy or mode family was added.

The distinct parameter `K` in
`eventually_RealB_le_densityConstant_log_of_actual_projectedOrders` is
still the active-modulus support constant in `q <= K*N^theta`. Its
positivity assumption and its use in the projected-order supplier are
unchanged. The actual compact proof continues to instantiate this
support constant with `(K := 1)`. It is not replaced by the new density
constant.

## 2. Budget and positivity are preserved

`P3BSmoothOuterBudget` still proves the same physical decomposition.
The main term is bounded by

    ((log(1/b)+delta)*(densityConstant+delta))*singularNormalization N.

The mass is nonnegative. The density majorant is nonnegative because
the new density constant and delta are positive, and the original
singular-series/log scale is positive. Thus both multiplicative
inequality steps keep their correct direction.

All three independent additive error payments remain present, with
one delta each:

1. The actual signed smooth PP error.
2. The ceiling cutoff `ceil(N^(nu*r))`.
3. The original half-product cutoff plus one.

The total is still

    (log(1/b)+delta)*(densityConstant+delta) + 3*delta.

The strip budget still feeds the mass supplier with delta/2. No strip,
cap or cutoff cost has been omitted or charged twice by the change.

`P3BUpperWallTerminal` selects

    delta = min 1 (tolerance/(densityConstant+log(1/b)+5)).

The denominator is positive. As before, delta^2<=delta and the displayed
budget imply the coefficient is at most
`densityConstant*log(1/b)+tolerance`. The original extra constant 5 is
retained. The `hDensityConstant` proof is passed to the generalized
lower-level budget theorem, not reconstructed from an unrelated cap.

## 3. Uniformity and same-width requirements are unchanged

The new density constant is fixed before tolerance, delta, the selected
width and the eventual N. The actual epsilon/retain/cap functions still
use the same selected delta at every occurrence.

The signed PP and mode hypotheses retain their original order:

    for every positive delta,
    for every positive width ceiling,
    choose one positive width below that ceiling,
    choose a uniform error constant,
    then eventually quantify N and all actual modes/charts/orders.

The wall terminal still restricts the chosen width by both the wall
budget and the physical roughness gap. The projected-order terminal
still restricts it by `baseline b kappa / 4`. The compact-mode terminal
keeps the same chart-level gap and the same omega in the actual
Fourier/mode consumer. There is no exchange of an existential width
with the eventual N or with the actual spectral/Fourier mode.

All original `hbelow` conditions are preserved. In particular the
backward-compatible compact wrapper now passes

    ... hb hb1 hkappa hbelow e h epsilon m ...

to the new theorem, including the previously noted `hbelow` position.

## 4. Old interfaces are exactly preserved

An independent literal comparison from each old theorem's name through
its final `:= by` confirmed that all five old theorem headers are
identical to the baseline, including binders, hypotheses, quantifiers,
coefficients and conclusions.

Each old proof now instantiates its matching generalized theorem at
`densityConstant := currentK`, proves positivity by the original
`norm_num [currentK]`, and passes the original arguments in their
original order. The support parameter K in the projected wrapper and
the physical gap `hbelow` are both retained.

The supporting `eventually_le_singularNormalization_of_logCube` in
`P3BWallPaidTerminal` is unchanged. The existing imports and physical
definitions are unchanged. A source screen found no new
`axiom`, `sorry`, `admit`, `sorryAx`, `native_decide` or `unsafe` token;
the parent's declaration-level axiom audit remains the actual trust
gate.

## 5. Minimum-closure justification and remaining premises

The five declarations form the existing single consumer chain:

    compact retained modes
    -> actual projected orders
    -> same-family smooth PP log-cube
    -> physical upper-wall suppliers
    -> actual smooth density/error budget.

Making the density coefficient explicit along this chain is necessary
to consume a separately proved Phase I density bound at a revised K'.
It uses the original proof bodies and leaves the old interfaces as
instances; it does not create a parallel upper-bound framework.

The change does not assert that any proposed K' density estimate holds.
It preserves the actual `hDensity` and signed-mode/PP hypotheses, and
adds no arbitrary spectral inequality. A candidate such as K'=6.7619
can be supplied only after its density estimate is established for
this same policy/coefficient family. This review therefore accepts
the interface extension, not hUpper or a Phase I counting root.

No source correction is requested by this review. Acceptance after
compilation should retain separate statuses for the generalized
conditional interface, its original currentK instances, and the
unproved actual density/distribution suppliers.

## 6. Final Phase I instance and evidence review

The verification-only `AuditPhaseIUpper.lean` was reviewed at SHA256
`0fc14b8ba5fcbb06935ba5f9b22f080a7ab1509c6473babf525e8f840432d0f8`.
Its `phaseI_threeQuarters_K0_actual_upper_instance` is the exact
specialization of the new actual compact consumer at b=3/4 and
densityConstant=67619/10000. The proof changes `log(1/(3/4))` to
`log(4/3)` by exact rational arithmetic. The original `hParameters`,
same-policy `hDensity`, same-rho `hModes`, width/precision order, and
the physical-gap `hbelow` remain explicit and unchanged in scope.
It does not prove either arithmetic hypothesis or the counting root.

The source manifest was checked against the five edited file hashes;
all matched the versions reviewed above. No additional compilation was
performed for this final review.

The F045/F050 source anchors were independently checked against
`short@e139be53476233d7e0c41ca452fbce04f9b2045c`'s
`docs/FORMULA_LOCK_1106.md`: F045 is the same-coefficient positive-product
upper transfer from density and signed distribution, while F050 is
the full bad-count bound K*log(1/b), retaining the physical geometry,
same rho and limit/precision order. The README uses them as source
anchors and does not claim that their frozen roots are newly closed.

Two evidence-wording issues were reported and have been addressed in
the README: the density constant is now explicitly a parameter whose
same-policy bound still needs certification, and the focused import
boundary is disclosed. The two declaration-subset overlays retain
only three definitions and five old arithmetic lemmas with their
original qualified names/types/bodies. They do not provide or certify
the full parent SW modules. The overlay manifest is retained as a
pre-build snapshot; final observed compilation/replay states belong
to `verification.json`.

**Final evidence review: PASS at the stated source-review scope.**
The README's zero Phase I root closures and zero frozen F-root closures
are accurate. Acceptance of the conditional constant interface remains
separate from its actual density/distribution suppliers and the final
counting theorem. No Lean source or README was changed by this reviewer.
