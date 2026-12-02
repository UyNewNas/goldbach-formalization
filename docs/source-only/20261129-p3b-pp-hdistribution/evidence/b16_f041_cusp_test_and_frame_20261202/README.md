# F041 actual cusp test and signed Fourier normalization

Base `747b98701dc654d30cf3b512e960cfb76258bdac` on
`codex/line-b-m001-actual-s1-20261201`. The frozen
[analytic appendix](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex#L709-L770)
uses exactly the common Fourier factor, the `Y0`-scaled Bessel test,
and the signed fixed-level coefficients entering the actual B15
cusp-one geometric sum.

## Trace test

`f041ActualCuspTests_admissible_and_budget` proves that the actual
test `spectralTest ell Y0` in B15 has positive `Y0`, is smooth,
and has topological support strictly in `(Y0/16,16 Y0)`.
All derivatives vanish outside that interval, including its endpoints.
The original quotient test with `dq/q` is integrable. The positivity
and mode budget use the actual nonempty beta shell and common clipped
frequency interval.

For fixed derivative order `d`, the weighted derivative test cost
uses the sum of the global per-order suprema
`sum(n <= d) Y0^n sup_q |d^n spectralTest(ell,Y0)(q)|` for each mode.
Its absolute sum against the original `actualCoeff (PD/C) sigma ell`
is summable. Its square is bounded by `K x^epsilon` on the same
occupied common interval, with the original common allowance
`X = x^(epsilon/(8*(d+3)+2))`. Derivative orders and modes can
use different evaluation points. The proof pays one existing
degree-`d` Fourier weight and chooses its constant and threshold
before the moving atom, mode and evaluation point.

The derivative and scaling calculations use the archived
`Part3OriginalFullModulusTestJets` (blob
`d4ce9301a7c98f117937e614ca29577c09e98d19`) and its phase and
Fourier-weight suppliers (blobs
`43fe6493d1a4c90a252ed163aa14572ebe9e44ad` and
`42d5a0eb3f32a8e5f506decead3663aa8b1b2999`) from
`4b9d2e95b777634723f400450ac4fdd4e7c37509`.
The port uses the already checked period-64 cutoff and weighted
lattice modules. The exact source and object hashes, the Lean
4.33.0-rc1 commands, and the type and proof-value dependency edges
are recorded in `compiler/`.

## Signed cusp frames

`f041SignedCuspPhase_mul_actualOldFourierCoeff` applies the exact
normalized-Haar circle Fourier translation law to the original
positive-width cusp-one section of a `Gamma0(z)`-invariant form.
At the B15 signed index `h`, multiplication by `e(-h/z)`
takes the old-chart coefficient exactly to the new-chart coefficient.
This holds in both physical frequency signs with the same signed index.
The attached coefficient and its two upstream frame suppliers were
compiled and independently replayed. The source pins record the
archived frame proofs and the pinned-API proof adaptations.

## Remaining manuscript input

The actual signed Kuznetsov identity on the B15 full-modulus sum,
its basis and measure inputs, and the ABL oldform packet transform
remain open. F041 then needs the regular and exceptional estimates
and the medium return. F044 retains its earlier fixed-source
closure. This checkpoint adds zero frozen formulas, S1 variants,
and numerical IDs.
