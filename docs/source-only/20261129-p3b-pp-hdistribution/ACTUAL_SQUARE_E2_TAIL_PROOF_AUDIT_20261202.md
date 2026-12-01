# Absolute Gevrey tail on the actual clean CRT rows

The signed CRT progression in `ana:E3-definition` uses the same Gevrey profile and the original two rough and two alpha slots. `actualSquareCRTWeightMass_le_polynomial` pays its exact absolute row-weight mass by `65536 * x^13`. This uses occupancy of the original Lambda to bound both dyadic widths, the original supports, one-bounded coefficients and total divisor counts. The unoccupied case has zero row-weight mass. [Frozen analytic appendix](evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex#L376)

`exists_actualSquareFullCRTNonzero_retained_power_tail` pays the complete signed nonzero series minus its retained same-cutoff sum by `524288 * x^(-A)` for every prescribed integer `A`. The threshold precedes the admissible atom and both dyadic labels. The estimate uses the existing rowwise Gevrey tail with exponent `A+13`. [Lean declarations](ImbalancedChen/P3BM001ActualSquareE2Tail.lean)

## Verification

Cloud Compile Private 8e1da5a7 job `e72268f92a8547eb842fda6c88479e8f` exited 0 in 38.229 seconds. The strict Lean `4.33.0-rc1` compile, both public axiom checks, independent `leanchecker --verbose` replay and fresh Lake environment target check passed. Both printed axiom sets contain only `propext`, `Classical.choice` and `Quot.sound`.

- Source SHA-256 `064c2f9eafe45a255192c455d9553307ba8ba604c828b4ad8369d58dbb01df58`
- Lean object SHA-256 `3cfcf38443ddf22b42f98e357e3826802f48bfadd9a8a55f6d7981c610b8ec1c`

This pays the absolute truncation error. The bound for the retained native bare prefixes remains open, so the full E2 spectral saving and the complete M-001 formula remain open.
