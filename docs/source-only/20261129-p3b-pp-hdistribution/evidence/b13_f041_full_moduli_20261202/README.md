# F041 full-modulus Fourier modes for the actual signed W4 block

The frozen [analytic appendix](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex#L703-L741)
first separates the physical Poisson amplitude and then applies the
classical trace formula at cusps infinity and one. Here
`f041ActualBeta_signedPoissonBlock_hasSum_fullModuli` puts each
separated mode on the original positive, level-coprime moduli with
the exact normalization `1/(c sqrt z)`.

The finite physical bank is enlarged while the unseparated amplitude
is still present. Off the original bank its factor `psi(c/C)` is zero.
The common enlargement is `1 <= c <= floor(32*C)`. On each actual
clipped frequency and beta key, `n/P, |u|/Y, z/Z` are in `[1,2]`.
Each separated test has support in `t > 1/16` and uses
`t = sqrt((n/P) (|u|/Y) / (z/Z))/(c/C)`. Hence `c < 32*C`
whenever that particular test is nonzero. This second support proof
permits the sum over all natural `c` with the explicit
`0 < c and Coprime z c` gate. The two Fourier phases and `D sqrt Z`
are moved outside this modulus sum. The original signed complete
sum and the original level and frequency carriers remain in the
equality.

Both prior theorem signatures in `P3BM001ActualSquareE2W4PoissonSeparation`
are byte-for-byte unchanged. Its native pointwise Fourier proof
now accepts the finite bank for the actual normalized amplitude
and serves both the original bank and the enlarged bank. The
Fourier cost bound at the original occupied-window scale is unchanged.

This is the full geometric modulus input to the signed cusp
conversion in the frozen `app:classical`. The actual signed spectrum,
packet transform, regular and exceptional norm bounds, and return to
the medium claim are still required. F041 remains OPEN. This work adds
zero frozen formula closures, S1 variants, and numerical IDs.
