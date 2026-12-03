# F041 signed exceptional test envelope

The same-sign exceptional coefficient in the archived marked trace is `exceptionalWeight (spectralTest ell Y₀) (tau lambda/2) / cos(π*tau lambda/2)`. The new proof reuses `ActualPrescribedPositiveJ20261112.exceptional_transform` for the numerator and keeps the denominator from `ActualPositiveNativeDiagonal20261112.nativeWeight`. The supplied spectral gap places the cosine above 1/2.

The literal cosine profile is the average of two translates of the Fourier transform of the original scale-one cutoff divided by its argument. Their frequency arguments are `±Y₀*cosh(u)/(2π) - ell(0)/64`. The fixed Schwartz map gives a uniform bound and a bound with two powers of `Y₀*cosh(u)`, both charged to `testWeight 2 (ell 0)`. Integration over the original positive half-line gives the envelope `(1+|log Y₀|)/(1+Y₀) * (1+1/Y₀)^(tau lambda)`. The small-scale split is at `-log Y₀`, and the exponential tail retains the actual spectral exponent.

`f041ActualSignedExceptional_test_bound` combines this with the verified opposite-sign test estimate on the unchanged `8*kTransform`. It supplies one fixed `Cexc` for the `hFE` and Fourier-weight inputs at any `J₀ ≥ 2` once the actual signed trace uses these coefficients. This step covers the pointwise exceptional test premise. The actual complete spectral family, its signed trace and the remaining regular transform and sieve inputs remain open. New Phase I terminal formulas and frozen formulas are both zero.

The build uses Lean 4.33.0-rc1 and Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. The attached receipts record warning-fatal compilation, both axiom roots, type and proof-value dependencies, and independent kernel replay.
