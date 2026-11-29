# dev-short clean-build checkpoint (2026-11-29)

## Scope and exact ref

- Attempted a standalone `lake build ImbalancedChen` for the initial conditional P6 closure at `dev-short@044e628c010e0bc84c233e8ef851ad4cdf39c2d5` (81 upstream Lean modules + the root).
- Executed under `/workspace/dev-short-compile`, Lean 4.33.0-rc1 with the pinned Mathlib and goldbach-lean project manifests; dependency source packages were linked to the exact existing pinned dependencies.
- Git clone HEAD was verified as `044e628c010e0bc84c233e8ef851ad4cdf39c2d5`.

## Observed result

- Lake began **rebuilding Mathlib**, rather than using its compatible prebuilt Olean cache. The build log reached `[947/956] Built Mathlib.Algebra.Order.Ring.Abs` at the bounded checkpoint; the dynamic total of targets was still growing.
- At that checkpoint the project had **0** `ImbalancedChen/*.olean` produced, and `ImbalancedChen/P6ActualP4BP5Endpoint.olean` did not exist in this fresh project.
- The redundant clean build was **intentionally cancelled** after ~513 seconds, rather than continuing to recompile an expanding Mathlib dependency graph. Exit code -9 means cancellation, **not evidence of a Lean source error**. Its last 45 log lines show successful Mathlib compilation, not a P6 source failure.
- Thus **no successful full root build** can be claimed from this attempt, including for the more recent branch head. The latest source snapshot adds P3 E1 and two separately verified scalar/endpoint files.

## Independently confirmed smaller results

- The upstream `dev@878197d` verification receipt records actual Lean elaboration and standard-axiom audit for the `P5OriginalElevenEventualAssembly` and `P6ActualP4BP5Endpoint` **conditional** theorems, with compatible source blob SHAs.
- A separately compiled source-matched P3 E1 `.olean` was located on the P3 compiler environment, blob `bc8555d22185efca6e9b209d234d9cbf82be8f2b`. It does **not** establish the full `UniformPrimeProductTarget`.
- `Short1106Endpoints.lean` contains two new Lean 4.33.0-rc1 statements (strict (b=3/4) scalar gap and conditional eventual count transfer). Direct compilation **exit 0**, `#print axioms` `[propext, Classical.choice, Quot.sound]`.
- `Short1106Scalars.lean` contains two new strictly rational 1106 upper/lower margin theorems. Direct compilation **exit 0**, same three standard axioms.
- These local checks used pinned existing built dependencies, **not** `lake build ImbalancedChen` on the full latest `dev-short` root.

## Next acceptance condition

Run a source-matched **incremental** Lean build of the exact latest `dev-short` root with pinned Mathlib `.olean` cache already installed (rather than rebuild Mathlib), then compare every exported theorem's type with its frozen 1106 formula and audit transitive axioms. Further source imports require a genuine, source-matched kernel proof rather than just SOURCE_ONLY/UNCOMPILED. The manuscript's unconditional claim remains OPEN: real Full87 density, signed uniform prime-product, P2 rectangle-to-arithmetic certificate, P4 actual upper supplier and P5 eleven means must still be discharged.
