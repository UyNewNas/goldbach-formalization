# Independent source review: Full87UpperApplicationCheck

Status: **SOURCE REVIEW ONLY — UNCOMPILED.** This is not a Lean acceptance,
independent kernel replay, or proof credit. No compiler job or Git write was
performed by this reviewer. The complete precision-indexed A witness choice is
still unfinished.

Date: 2026-12-08 (Asia/Shanghai).

## Reviewed source binding

- B pin: `11dc833d50abdf7b967ba0cadfcc86f7a823d093`.
- A source pin: `f81c00e9b5d2ae48b67c81802724eae1afbd554b`.
- Original consumer blob: `ef0ad20eba2f4692f6fb284e31c8e33adbd9b17a`.
- First reviewed candidate: 167 lines; SHA256
  `e3643941808ef2edef382e0b8f10ed63b257915ad9c3b543814b7e8d8dfabf8a`;
  Git blob `5dc6b4137c334ce424c5225e849d3a39cb375a8c`.
- Corrected candidate reviewed below: 171 lines; SHA256
  `fdbff737abe09c2107c0aa04da656df3210398e0a957680f1cff5b164992e8c5`; Git blob `a83ea5051f63d8f7a671ef4e6e29cad1dc0e5b58`.

The root agent made the two local `dsimp only` corrections while this review
was running. The reviewer read the corrected file and computed its binding
without invoking Git.

## 1. Concrete pre-correction defect: let binders consumed by intro

The original hMajor proof used:

```lean
filter_upwards [hRoughMajor delta hdelta] with N hMajorN
intro hEven k
```

The B consumer's predicate after `Even N` contains `let w`, `let z`, `let L`,
`let Q`, `let rho`, followed by `forall n : Nat`. Lean's `intro` consumes a
leading `let` as a binder. Thus the name `k` can bind `w : Real`, rather than
the desired natural-number argument, and the later `(k : Int)` is invalid.
The original cap proof's `intro hEven q _hq hq` has the same concrete binder
misalignment: those three names consume `w`, `z`, and `L` instead of the
modulus and its hypotheses.

This behavior is confirmed by pinned implementation sources:

- Lean `v4.33.0-rc1`, `src/Lean/Meta/Tactic/Intro.lean`, blob
  `108eec7e9cb1a4b81baefcff801e6b4d6ccb04f7`: `introNImp` has an explicit
  `letE` branch that creates a local let declaration and consumes one name.
- Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`,
  `Mathlib/Order/Filter/Defs.lean`, blob
  `e767332d42aad0d343d998ec86172dc0c46297b8`: `filter_upwards` runs
  `try dsimp -zeta only [Set.mem_ofPred_eq]`, so it deliberately retains
  these let binders before introducing its `with` names.

The corrected candidate now uses, respectively:

```lean
intro hEven
dsimp only [actualKeep, actualTag]
intro k
```

and

```lean
intro hEven
dsimp only [actualKeep, actualTag]
intro q _hq hq
```

This is the appropriate finite source repair: it explicitly zeta-reduces the
five target lets before introducing the actual universally quantified
variables. This assessment remains static; no compilation of the corrected
candidate has been observed.

## 2. Consumer argument order

The final application preserves the original argument sequence:

| Original consumer position | Candidate argument |
|---|---|
| K and existing geometry, positivity, reserve hypotheses | Original K/hK and all unchanged hypotheses through hbelow |
| omega, ell, tau, e, historical m | `nu*beta(delta)^2`, `nu*beta(delta)`, tau, cast d.e, d.m |
| hω, hωmax, hEll, hell, ht, he | Four scalar proofs, then unchanged ht/he |
| keep, tag, htag, hfirst | Literal actualKeep/actualTag, then two prefix proof holes |
| J, hJ, t, khol, RM, RH, lambda, RE, inputs | Unchanged original sequence and types |
| hMajor, hDensity, hCap, hAbove | Majorant conversion hole, original hDensity, cap conversion hole, original hAbove |

There is no reversal of htag and hfirst. Type parameters M/H/E and all
Countable, MeasurableSpace, MeasurableSingletonClass and Fintype instances
remain present. The original ClassicalInputs package is passed intact; none
of its eight external inputs has been substituted, discharged, or deleted.
Its actual applicability remains an obligation.

## 3. Same rho and pre-N precision choices

The candidate binds `beta`, `tau`, `r`, `n`, `fallback`, and `d` as functions
of precision before introducing eventual N. Every hRoughMajor, hDensity and
hStrictSupport reads the identical expressions:

```text
keep(width(r(delta)), n(delta), d(delta), fallback(delta), N)
tag (width(r(delta)), n(delta), d(delta), fallback(delta), N)
w = N^(nu*beta(delta)^2)
z = N^(19/96)
L = N^(nu*beta(delta))
cap = N
tau = tau(delta).
```

This is the literal expansion of `P1Full87ActualTaggedCoefficient.rho` from
A blob `ed6350980c94db51ba8adcc80e14593c688887f0`. No second coefficient,
changed carrier, altered cutoff, or substituted keep/tag appears.

The historical B mesh is `(d delta).m`; the finite fallback mesh is separately
`fallback delta` inside keep/tag. The candidate does not equate them.
Likewise `d.omega` stays inside OriginalData; B's roughness exponent is
explicitly `nu*beta(delta)^2`. It does not identify source omega with B omega.

The eventual hypotheses allow their own thresholds, which may safely be
intersected by the original B consumer. No stronger uniformity in precision
or N is asserted.

## 4. Actual A projections, without a completed selector application

After unfolding the named A rho and passing from the selected N0 to an
eventual statement, hRoughMajor is exactly the majorant component of
`P1Full87OriginalFourthTaggedDensity.exists_original_fourth_tagged_source_gain`.
hStrictSupport is exactly its final support component, including Squarefree,
Coprime N, and the strict exponent 599/1000.

The candidate assumes these two projections. It does not invoke the A
selector or construct its witnesses. In particular, the variable d is an
arbitrary precision-indexed OriginalData in this anonymous interface check;
it has not yet been tied by an implemented choice to
`sourceData originalRows4 originalAdmission4 e q chi omega_src`.
The bounds on fallback, betaMax and sigma, the e/chi/q selection, the positive
tau0 with tau <= tau0, and the original N0 schedule have not been constructed
here. They are needed for the eventual application of the A selector even
though the B consumer does not consume all of those facts directly.

Accordingly this file cannot be credited as having selected the complete
original-fourth family, paid hRoughMajor/hStrictSupport unconditionally, or
proved an unconditional B terminal. The header and source record correctly
retain the unfinished witness-choice boundary; later reporting must retain
it too.

## 5. Remaining proof steps after the let repair

### Prefix suppliers

The existing tag supplier has the literal body of B `preservesFirst`;
unfolding `P3BActualTaggedRankTwo.preservesFirst` and the two local policy
aliases is sufficient. Binder names p'/q' versus r/s are alpha-equivalent.

The existing singleton supplier has the literal body of B
`historicalFirstTests (d.e : Real) d.m N p`. Its theorem is stronger than the
restricted rough-prime interface, so unused N >= 2 and membership premises
are harmless. There is no missing condition supplied by suppressing them.

### Scalar exponents

`mul_pos hnu (sq_pos_of_pos hBeta)` gives positive B omega.
For hωmax, `0 < beta < 1/8 < 1` yields beta² < beta; multiplication by
positive nu followed by `nu*beta < 1/1000 < 19/96` has the correct direction.
The square/linarith pattern already appears in the accepted A density source.
The hEll and hell arguments are the weak forms of the original positive and
strict nu-beta inequalities.

The local names `hb` and `hb1` in the hωmax tactic shadow the outer b
hypotheses only inside that tactic block. Their use is mathematically correct
and does not change the arguments previously passed to the consumer.

### Majorant

With k now the natural-number variable, `hMajorN hEven (k : Int)` elaborates
through its source lets by ordinary function application. The existing
unconditional identity `actualSmallRoughIndicator_eq_sieveProduct_natAbs`
then has exactly the required orientation. `Int.natAbs_natCast` reduces the
right-hand divisor argument to k. The natural ceiling `Nat.ceil z` stays
unchanged, including the k = 0 case.

### Cap

The corrected hq is the nonzero hypothesis for the same unfolded rho, so
`(hSupportN hEven q hq).2.2` selects the strict numerical support bound.
Intersecting with eventual N >= 2 supplies `1 <= (N : Real)`.
`Real.rpow_le_rpow_of_exponent_le` is used in the correct increasing-exponent
direction, since `599/1000 <= 3/5`. Applying `hstrict.le.trans` is valid.
The unused q-in-Q assumption is intentional: A bounds every nonzero
coefficient, which is sufficient for the more restricted B cap premise.

No further concrete proof-body defect was found in this static review.
Joint import resolution, elaboration, generated objects, kernel replay and
axiom checking remain unperformed for this candidate.

## 6. Unchanged numerical and analytic obligations

A whitespace-insensitive comparison against the pinned upper source,
substituting only omega, ell, keep and tag with the displayed actual family,
confirmed exact equality for all four checked blocks:

- the J/typeclass/ClassicalInputs block;
- hDensity;
- hAbove;
- the original final conclusion.

hDensity still assumes the numerical upper bound
`(densityConstant + delta) * (singularSeries N / log N)` for the same rho.
No raw parent6 minus cell integrals plus eta result is relabelled as this
numerical estimate, and no density argument is supplied by this check.

hAbove keeps the order `forall delta widthMax > 0, exists width`, with one
width and CA before eventual even N; the actual Row equality, both non-Brun
exclusions, conductor cutoff using `subhalfConductorExponent (3+16)`, physical
cutoff `floor N^(191/384)`, and log accuracy 17 are all unchanged.
The same d/r/n/fallback/beta/tau family is used inside its mode remainder.

## Review disposition

The two pre-correction intro/let misbindings have a concrete, scoped source
repair in the reviewed 171-line version. No proof-range expansion or changed
mathematical assumption was needed for that repair. All other inspected
interfaces match at source level. **The file remains UNCOMPILED, its complete
precision-indexed A witness choice is not finished, and no new theorem,
formula, S1 root, numerical endpoint, or acceptance credit follows.**
