# F043 The bounded product of the modulus and Medium length

The frozen anchors are `eq:current-PP`, `coef:three-monomials` and
`coef:prime-product-insertion`. The consumer is the original F040
`Row.mode_error_eq_sum_medium_discrepancies` after the short and
rough-rank-two moduli from `68037acf7813` have been removed.

For an actual owner with complete local scale `x` and selected length `U`,
the unpaid part with `q*U ≤ x^(1/2-ζ)` is placed in the third modulus slot.
The endpoint is `x^(1/2-ζ)/U`. The first and second coefficients are unit
masses at 1. The third coefficient is the original signed upper tagged
`rho` restricted to this part of its physical support. Positivity,
squarefreeness, target coprimality and the rough prime cutoff come from
the original small/rough representation.

The numerical proof checks the four strict F041 tests for this endpoint
with the actual owner scale and `σ = ζ/2000`. The accepted F041 return is
used with the same registered `ClassicalInputs`. The proof absorbs the
sum over actual owners and the original F040 mode scalar. The audit
checks the exact decomposition of the unpaid `modeBlockMass` error into
this estimated sum and the complementary sum with `q*U > x^(1/2-ζ)`.

The existing no-medium proof for the literal Full87 read is
`P3BOriginalFull87NoMediumRetainedModes` (Git blob
`69d20b5eab33e9cd287f4d3ca5eef79fb1c40cb4`). Full F043 remains open.
The analytic bound for the complementary Medium sum and the final smooth
aggregation on the original Full87 read are pending. This new Medium
module is compiled on the actual tagged compiler. The separate joint
compilation with the P1 Full87 read remains pending.
