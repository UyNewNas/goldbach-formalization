# Actual retained S3′ CRT frequencies in the original E3 source

The frozen `ana:E3-definition` has one reciprocal `d` outside the fixed-`d` sum and denominator `q*r*s` inside. The two rough and alpha slots, signed `a`, original clean predicate and both frequency signs remain explicit. The only outer `q` weight is the fixed Gevrey cutoff. [Frozen analytic appendix](evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex#L376)

- `actualSquareRetainedCRT_eq_E3FixedD` combines the proved physical CRT character with the original clean gate, producing the exact `V/d` normalization.
- `exists_actualSquareFullCRTNonzero_retained_tail` gives the complete-to-retained Gevrey Fourier tail on the actual carriers. The mesh uses `H = 20*Q*D*R^2*(log x)^5/V` and the estimate is `8*x^(-K)` times the absolute mass of the original CRT row weights.
- `actualSquareRetainedE3FixedD_eq_nativeSource` transports these terms to `E3Finite.source`. The positive coordinates form their original encompassing intervals, with the original first alpha support mask and primitive `q` test. The frequency coordinate enumerates the original signed interval, and the second alpha sum stays inside each cell.
- `actualSquareRetainedCRT_eq_nativeWeightedRectangles` invokes the existing exact reciprocity and rectangular transport to the native bare coefficient and physical smooth weight. [Lean declarations](ImbalancedChen/P3BM001ActualSquareE2.lean)

## Verification

Cloud Compile Private 8e1da5a7 job `b8b3d822ae1347c280bd9d51eca5fbb3` exited 0 in 62.030 seconds. The strict Lean `4.33.0-rc1` compilation, all four public `#print axioms` tests, independent `leanchecker --verbose` replay and a fresh Lake environment target check passed. Each printed axiom set contains `propext`, `Classical.choice` and `Quot.sound`. The cold native E3 sources used in the overlay were matched to their exact committed source hashes.

- Source SHA-256 `b1df1645e643ac6aff0b9abd944b756caff88955c45b4fb59e95625e8ef5f20a`
- Lean object SHA-256 `699e89a827ac86e189bdd4f56cccf17a48491c8d22804bd0f9e8f19a9d1a6816`

The uniform bound on the exact native bare prefixes remains needed for the E2 spectral saving. The repository provides the five-coordinate variation bound conditional on those prefixes and the later scalar spectral-polynomial comparisons. This checkpoint closes zero complete manuscript formulas.
