# Actual S2′ rejection at the fixed cutoff

The frozen `ana:cross` argument removes `(m,s) > 1` with `nm = a` still excluded. `actualCrossRejected` is precisely that summand of `actualDyadicDispersionS2_eq_restored_sub_rejected_sub_exact`, with the original signed congruence, both cutoff factors and the original complex coefficients. [Frozen analytic appendix](evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex#L184)

`actualCrossRejected_norm_le_prime_moments` first bounds the norm of the original complex sum. The pointwise weight has prefactor `4 * U / (Y * 2^k)` and divisor weight `tau(q) * tau(d)^3 * tau(r) * tau(s)^2`. Each rejected tuple supplies a prime from its active right rough coefficient. On the signed nonzero shift `a - nm`, the three original modulus factors are divisors. Their weighted sum costs at most its divisor count to the eighth power. Grouping the two original physical slots by their positive product supplies one further divisor count at `v = nm`.

`actualCrossRejected_norm_log_saving` applies the actual signed shifted moment and the right dyadic divisor-square moment to each retained active prime. The two moments supply two reciprocal factors of that prime. The telescoping tail and the original rough cutoff pay every prescribed logarithmic power. `actualCrossRejected_fixedCutoff_log_saving` instantiates this result at the same Gevrey cutoff in the actual dispersion formula. [Lean declarations](ImbalancedChen/P3BM001ActualCrossRejection.lean)

## Verification

Cloud Compile Private 8e1da5a7 job `eb698943f2eb47ed8cc137b270f49182` exited 0 in 47.965 seconds with Lean `4.33.0-rc1`. It passed strict compilation with `lean -j2 -M11000 -DwarningAsError=true`, independent `leanchecker --verbose ImbalancedChen.P3BM001ActualCrossRejection`, and a fresh Lake environment target check. The three stated estimates were checked with `#print axioms`. Each depends only on `propext`, `Classical.choice` and `Quot.sound`.

- Source SHA-256 `2bfe31fcb12b51aa78ccd66c80ec77ffbeb08e489bb4d9c21feb1d31d3d7b286`
- Lean object SHA-256 `7c011b0097d235bea1a1d20687f451bbee885899594aa57eca883f409ebe8016`

This closes the noncoprime correction in `ana:cross`. The complete M-001 formula still requires the other dispersion terms and their final assembly.
