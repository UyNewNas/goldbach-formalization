# F041.M.test — zero-mode equivalence dependency review

Status: THREE_MODULES_STRICT_PASS / ONE_MODULE_INDEPENDENT_KERNEL_PASS / REMAINING_REPLAY_RUNNING.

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

The old uncorrected task and the first failed combined-stack task were
cancelled/closed. `V4MaassLogTest` now passes strict compilation at source
commit `962fde526ed24f45f5923660ced33393601314c6` (Lean 4.33.0-rc1,
`-DwarningAsError=true`, exit 0). Source SHA-256:
`e613ab95ea471c618bade9efc16d53d95a4c08f4471cb63b0fd563ea81e8cf36`;
OLEA SHA-256: `9ce47c30c0e369bd1ab7fc032ba35d40def5d04f075e3262ac3706286f25e0a9`;
ILEAN SHA-256: `6b38ca94af4c0a584b484007871ff8031ec962ce2b4290ec0340288619440bd4`;
strict-log SHA-256: `b8da7fe5e49daedca50b47b92c07d19fe225a273943349e1a56d82b3f6022f19`.
Independent `leanchecker --verbose` replay task
`16179fa6d1b143b7a48d7a79cffbceb8` also passed (exit 0, 191.66 s),
with kernel-log SHA-256 `836487e5f0a9ef9fd52ee27ec62f8bab5604c919787e1485b4bf0a52d79660d4`.
The complete receipt is archived at
`evidence/f041_v4_m_test_kernel_20261213/verification.json` (commit
`03302731929c215808246894eae79cbee9cda54c`).
`V4MaassZeroHeight` has been submitted as task
`e82ef606ac014cf49580fbe44f7b88aa`; it remains queued. The packaged
`V4MaassZeroModeEquivalence` remains uncompiled.

## Latest checkpoint (round 76)

All three M.test candidate modules now pass strict compilation with warningAsError.
The physical-height module receipt is 48279624c6351ca910ec409c04eaef3567caae50;
the exact equivalence receipt is 5f409356259637083d455cba01fdc2841da7d78f.
The independent kernel replay task 43941afbe7ec4976ab7e10b91d5a5af6 is running;
only V4MaassLogTest has confirmed independent replay so far.

Rechecked the actual V4 blueprint: M.strip requests local L2, whereas the
compiled M.test uses local L1 plus the Mathlib distribution uniqueness lemma.
This proves the exact M.test endpoint by a shorter route, but is not evidence
that the separately registered M.strip L2_loc statement has been formalized.
M.smooth is explicitly conditional on the classical space being defined by
smooth closure. M.complete remains the actual quotient completeness inclusion,
not a new external hypothesis. Neither node has been marked accepted.

## Boundary

This equivalence characterizes the already-defined annihilator subspace. It
does NOT prove that a complete classical Maass eigenfamily spans that
subspace. In particular, P13-P25 actual eigenfamily existence, finite
exceptional subtype, orthonormality, completeness, and exact DI Fourier
normalization remain separate obligations. No external theorem is silently
imported, and no F041 signature is marked accepted.
