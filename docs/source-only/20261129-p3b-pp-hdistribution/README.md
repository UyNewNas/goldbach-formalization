# Mainline B — actual smooth-outer signed PP path

**2026-11-29 · manuscript-calibrated evidence.** This is a **source-only Draft PR**, not a declaration that P3.5, P3.6, P4B.4 or the unconditional main theorem is closed.

## Correction of mathematical direction

The frozen 2026-11-06 manuscript, `paper/release-20261106/en/argument.tex` (final bad-semiprime bound) and `coefficient-appendix.tex` (prime-product insertion), applies the distribution estimate to a **fixed finite family of licensed smooth prime-product weights**. The literal sharp indicator `P4BLabelledPairDictionary.W` is compared to a **nonnegative smooth outer approximation**; positive boundary-strip and Fourier/derivative losses are paid separately.

The existing conditional `P3BActualDistributionTransfer.lean` works **if** a signed `O(N/log³ N)` bound on sharp `W` is supplied. This is logically correct but **stronger than the manuscript's required P3 output**, so it is a retained optional bridge, **not the mainline P3.6 target**. Do not divert P3.5 resources to proving that stronger sharp estimate.

## Genuine finite smooth-outer bridge (new)

`ImbalancedChen/P3BActualOuterIntegerShift.lean` supplies five finite identities/inequalities, each with Lean proof terms:
1. `modEq_iff_dvd_dist` — `m ≡ N [MOD q] ↔ q ∣ Nat.dist m N`, including `m>N` and modulus zero;
2. `sum_weighted_divisorSum_dist_eq_modEq` — exact signed-`rho` Fubini on any finite weighted carrier;
3. `RealB_cast_le_labelled_outer_congruence_mass` — use the *existing* pointwise sieve majorant and `sharp W ≤ outer V` to upper-bound the original bad count by the smooth labelled progression mass, with explicit `z + (T+1)` losses;
4. `labelled_outer_congruence_eq_density_coprime_signed_PP` — exact finite decomposition into **same-`rho` physicalDensitySum, weighted coprime correction, and signed primeProductSignedError on V**;
5. `RealB_cast_le_labelled_outer_density_plus_PP` — combines (3) and (4), with no unproved prime-product estimate in the proof.

The only counting input is the already-used `hmajor` premise, provided by `ActualUpperCountingInputs.attachedUpperCoefficient_majorant` on a suitable actual attached coefficient. Crucially, the multiplier is nonnegative as a **whole physical divisor sum**, even though individual `rho q` are signed. Nothing substitutes `N-m=0` for outer products above N.

## Reuse the pre-existing P4B smooth objects

The branch already has source-only modules:
- `P4BSmoothPhysicalPairOuterRamp.smoothPhysicalPairOuterRamp`: smooth positive outer weight, `W ≤ V`, literal physical product support `< exp(width)*N`;
- `P4BLabelledOuterPushforward`: exact product-fibre pushforward and coprime/progression identities, **not** an actual signed distribution estimate;
- `P4BOuterCoprimeElimination`: zero correction when **nonzero smooth outer support** meets the actual prime-roughness gate;
- `P4BSmoothProfileCommonCompactSupport` and `P4BSmoothPrimeVariableProfile`: qualitative smoothness/support bounds. Uniform derivative/Fourier budgets still need quantitative proofs.

The next production provider should instantiate **the existing** smooth outer V, complete the actual support/roughness and boundary strip licenses, then establish the smooth-weight signed PP estimate from the original P3.5/P3.6 proof with one common Q/rho.

## Verification and scope

**Lean 4.33.0-rc1 / pinned Mathlib, P1 32GB compiler:**
- Both `P3BActualDistributionTransfer` conditional terminal declarations **passed direct Lean checks with their actual imports**; `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`.
- Six finite chart declarations in `P3BActualRankTwoChart` **passed an isolated Lean check** where their imported `Part3PrimeProductChartTransfer` definitions and helper proofs were reproduced *exactly* in a standalone scratch file, as that module lacks a cached `.olean` in P1. This is **not** the same as building the original source import closure.
- The initial three integer-shift/outer sieve declarations **passed direct Lean compilation** against existing project `.olean`; the two algebraic signed-density identities were then also tested in the same isolated environment, with `#print axioms` for `RealB_cast_le_labelled_outer_density_plus_PP` returning the standard three axioms. The exact branch CI still needs to verify this combined five-declaration source.
- No `sorry`, `admit`, `native_decide`, `unsafe`, or new axiom. Do not change P1–P5 board statuses until the matching source SHA, kernel replay and axiom checks complete.

## Actual unfinished mathematical gates

1. Instantiate the original smooth outer `V`, with **same** actual `attachedUpperModuli` and `attachedUpperCoefficient`.
2. Prove *outer* active support roughness so the coprime correction is exactly zero; **sharp W** roughness alone is insufficient.
3. Bound smooth outer mass by `J_b + η` and pay the physical boundary strips and parameter order, including true product wall `exp(width)*N`.
4. Prove the licensed finite **smooth** rank-two signed PP estimate from P3.5/P3.6, with full chart decomposition, residual payment, and common threshold.
5. Combine the numerical `hdensity`, smooth `hPP`, and outer mass; only then close `hUpper`.

All P1–P5 production source trees remain unchanged; this PR is an independently reviewable set of source-only candidate bridges and verification evidence.
