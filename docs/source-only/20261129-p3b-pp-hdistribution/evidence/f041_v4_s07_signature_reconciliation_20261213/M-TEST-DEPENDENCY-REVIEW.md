# F041.M.test — zero-mode equivalence dependency review

Status: SOURCE_CANDIDATES_WRITTEN / STRICT_COMPILATION_QUEUED / NO_ACCEPTANCE_CREDIT.

## Exact target

The existing definition is
`allFrameCuspSubspace N hN = ⨅ g, ⨅ ψ : HeightSeed, (ℂ ∙ frameZeroSeedL2 N hN g ψ)ᗮ`.
Its existing characterization is `mem_allFrameCuspSubspace_iff`, i.e. orthogonality
to every original compact height-zero Poincaré seed in every integral cusp frame.

The V4 candidates now aim to prove the exact equivalence:

`V ∈ allFrameCuspSubspace N hN`

iff

`∀ g, ∀ᵐ y ∂(volume.restrict (Ioi 0)), frameFourier N hN g V 0 y = 0`.

## Forward implication, candidate chain

1. `V4MaassLogTest.lean`:
   - compact logarithmic tests are identified with the original smooth height seeds;
   - `tested_logMean` turns cusp orthogonality into zero pairings against every
     compact logarithmic test;
   - a local bump equal to one near each point pays local integrability;
   - Mathlib `ae_eq_zero_of_integral_contDiff_smul_eq_zero` yields logMean = 0 a.e.
2. `V4MaassZeroHeight.lean`:
   - use a measurable null hull of the logarithmic bad set;
   - `lintegral_deriv_eq_volume_image_of_monotoneOn` for exp proves its image is
     still null because the Jacobian integral over the hull is zero;
   - the inverse log map transfers logMean = 0 a.e. to physical height y>0.
3. `V4MaassZeroModeEquivalence.lean`:
   - packages the forward implication with the reverse implication;
   - the reverse uses the existing exact physical pairing
     `frameZeroSeedL2_inner_eq_fourier`, so no extra smooth-density hypothesis
     is required for that direction.

## Reused historical providers

- `mem_allFrameCuspSubspace_iff` and
  `frameZeroSeedL2_inner_eq_fourier`:
  `Part3ActualFrameZeroSeedMellinResidue.lean` /
  `AllNormalizedCuspAnnihilator20261026b`.
- `tested_logMean`, `test_dense`, `logVector_fromLog`:
  `Part3ActualLogHeightTests.lean`.
- A historical alternative exists in
  `Part3ActualLogHorocycleAdjoint.lean` (`mean_local`,
  `log_adjoint_ae`, `logMean_memLp`); it is not counted as accepted in this V4
  candidate stack and should be reused only after its exact source and build
  provenance are checked.

## Current compilation

The old uncorrected queued task was cancelled. The current sequential strict
compile task is `c738913dfebb4aa5ba61bd2b2a799725` and contains, in order:
`V4MaassLogTest`, `V4MaassZeroHeight`,
`V4MaassZeroModeEquivalence`.
At the time of this note it remains queued; no strict pass, kernel pass,
or axiom audit is claimed.

## Boundary

This equivalence characterizes the already-defined annihilator subspace. It
does NOT prove that a complete classical Maass eigenfamily spans that
subspace. In particular, P13-P25 actual eigenfamily existence, finite
exceptional subtype, orthonormality, completeness, and exact DI Fourier
normalization remain separate obligations. No external theorem is silently
imported, and no F041 signature is marked accepted.
