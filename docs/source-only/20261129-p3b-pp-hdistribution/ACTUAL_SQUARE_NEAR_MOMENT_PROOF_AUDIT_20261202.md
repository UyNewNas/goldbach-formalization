# Signed off-diagonal divisor moments for the actual S3′ product window

The near-pair and common-factor deletions in `ana:clean-set` retain the exact equalities as exclusions. The needed divisor moments therefore use the signed nonzero shift `a - v` on the full positive product window, with `(v : ℤ) ≠ a`. [Frozen analytic appendix](evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex#L211)

`mixedShiftedDivisorMoment_offDiagonal_le` combines the proved short-divisor majorant, the pinned translated progression count at multiplier one, and the harmonic divisor mean. Cauchy–Schwarz supplies the finite mixed moment with arbitrary product and shift powers. `eventually_mixedShiftedDivisorPowers_offDiagonal_le` chooses the cutoff and fixed integer exponent from the given polynomial residue range. It supplies `C * x * (log x)^E` with the threshold, constant and order uniform in the signed residue. The product-order-one and unweighted wrappers instantiate the same carrier. [Lean declarations](ImbalancedChen/P3BM001ActualSquareNearMoment.lean)

## Verification

Cloud Compile Private 8e1da5a7 job `07a9cb5f576d45bb84e61ec3b8692387` exited 0 in 51.181 seconds. The strict Lean `4.33.0-rc1` compilation, all four public `#print axioms` tests, independent `leanchecker --verbose` replay and a fresh Lake environment target check passed. All four printed axiom sets were `propext`, `Classical.choice` and `Quot.sound`.

- Source SHA-256 `707d302a9d5357851df3c68606c005c99820af83a586ee64ee9df7330e1e2575`
- Lean object SHA-256 `ea214207e0e70b3221d1baecbb2f9ba92886358a5184f18a6bd1ed4cc7c9559f`

The estimates supply the shifted-moment inputs for the weighted near and common-factor terms. The moment module closes zero complete manuscript formulas.
