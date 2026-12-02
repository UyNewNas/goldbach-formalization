# Absolute convergence before grouping the full B15 holomorphic basis

`holomorphic_absolute` is the archive theorem before grouping by weight. It bounds the sum of individual basis-term norms by the weighted test moments, using the verified basis mass at both original cusp frames. The estimate includes `j = 0`, i.e. weight two. The archive's older `OriginalData` wrapper is replaced by a call at the actual B15 signed carrier.

`f041ActualBeta_signedPoissonBlock_holomorphic_absolute` uses each occupied `(q.1, q.2)` in the original signed dyadic beta carrier, each occupied index in the same Poisson interval, and the exact marks and spectral scale used by `f041ActualBeta_signedPoissonBlock_hasSum_positiveHolomorphic`. The absolute value of the actual signed mark supplies the index of the cusp-one Fourier coefficient. Positivity and nonvanishing follow from the original support and the nonzero residue. The conclusion is summability over all individual vectors of the full dependent basis, before grouping by weight.

F041 remains open at the original residual and spectral estimates. No frozen formula or numerical certificate is newly closed in this scope.
