# Actual Full87 joint density schedule

Base commit: `f2a0756a14e5d3058f0f281ac22d3cb820e8e9b3`.

State: **DEPENDENCY_AUDITED**. Independent kernel replay: **PASS**.
New locked manuscript formulas closed: **0**. New G19 rows: **0**.
No fresh whole-branch build is claimed.

## Exact accepted statement

`ImbalancedChen.P1Full87ActualJointDensity.exists_actual_finite_presieve_source_gain`
uses the actual current finite-eighth policy and its literal
`actualSmallRoughRho`, with finite above-mu fallback enabled.

For explicit original-format fourth wire records and positive nu, eta and
betaMax, the theorem chooses a joint schedule:
trim r, eighth resolution n, e and chi, archive resolution q and omega,
finite fallback mesh m, beta, then N0. All choices precede N.

In particular, beta is chosen AFTER m and satisfies:
- 0 < beta < min(1/8, betaMax);
- nu*beta < 1/1000;
- nu*beta < sigma(m)/128.

For every sufficiently large even N, set
w=N^(nu*beta^2), z=N^(19/96), L=N^(nu*beta). With the same actual rho,
the physical reciprocal-totient density, normalized by log(N)/singularSeries(N),
is strictly less than the normalized raw density of the actual ideal sixth
parent minus the sum of all original 87 cell integrals plus eta.

The identical rho also satisfies the all-integer upper sieve majorant and
both active support bounds: q < N^(299/500+nu*beta) and q < N^(599/1000).

## Source derivation and reuse

Frozen manuscript:
`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`.

- `paper/release-20261106/en/sieve-appendix.tex`, `sv:eighth-density`:
  original eighth-stage integral gain.
- The same file, `sv:finite-realization` and `sv:upper-projection`:
  positive projection of the same complete retained policy and parameter choices
  before N.
- `paper/release-20261106/en/coefficient-appendix.tex`,
  `coef:parameter-order`: fix the policy and positive reserves before beta;
  the later fine endpoint mesh is a separate choice.

Let S be the ideal sixth parent, F the actual rounded eighth policy on the
ideal fallback, and T the same eighth policy on the finite fallback.
The proof combines exactly three costs:

1. `P1Full87ActualIntegralGain.exists_ordinary_source_gain`:
   norm(raw F) < norm(raw S) - sum87 + eta/3.
2. `P1HistoricalFifthFiniteFallbackArchivePreservation.exists_fifth_raw_density_payment`,
   transported by
   `P1Full87ActualOwnerCoverage.finite_eighth_raw_difference_eq_fifth`:
   norm(raw T) < norm(raw F) + eta/3.
3. `exists_actualSmallRoughRho_density_le_full_reserve`, once on the entire T:
   norm(physical T) <= norm(raw T) + eta/3.

The actual fourth integer admission and indexed fifth geometry discharge
the raw-payment geometry premises. This does not assume a signed gain or
an absolute comparison of two physical coefficients. It spends no fixed
densityReserve/8; the total tolerance is arbitrary eta.

The same-rho majorant uses `actualSmallRoughRho_majorant`.
The two support bounds reuse
`P1Full87ActualPhysicalSupport.actualRho_lt_theta_add` and
`actualRho_lt_inflatedTheta`.

## Verification

The recorded run freshly compiled the exact source, independently replayed
the whole module with leanchecker, and audited its one public declaration.
Its transitive axiom set is exactly propext, Classical.choice and Quot.sound.
The two redundant ring locations produce linter warnings only.

`VALIDATION_RESULTS.json` records commands, exits, source/object/log hashes,
the pinned Lean/Mathlib versions and effective import context.
`RUN_CONTEXT.json` records the job and review boundary.
`OwnedAudit.lean` reproduces the accepted declaration audit.

## Remaining boundary

This removes the joint-parameter and combined-error obligation for the
current raw retained Full87 tree with beta attachment. The sixth/fifth
endpoints are not thereby converted into the final finite coarse alphabet.
The subsequent tagged ALL/ANY fine coefficient, its changed-cell density
payment, rank/selected-square factorization, signed PP, the complete All22
numerical endpoint and original fourth payload authentication remain open.
The actual ideal-sixth parent on the right is still not a proved K endpoint.
Thus this supplies F030/F035/F037 dependencies without closing a new full
locked formula or affecting the user's independent G19 verification.
