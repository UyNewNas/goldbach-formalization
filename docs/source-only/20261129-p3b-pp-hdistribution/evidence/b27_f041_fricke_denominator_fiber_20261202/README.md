# F041 actual Fricke denominator fibre

At each positive level $N$ and fixed positive denominator $d$, the
actual zero-cusp denominator fibre is indexed by the literal
determinant-compatible `ZeroResidue N d` and an integral translate.
`zeroDenominatorCosetEquiv` is the equivalence

$$\operatorname{ZeroResidue}(N,d)\times\mathbb{Z}
  \simeq \operatorname{ZeroDenominatorCosets}(N,d).$$

The checked summation instance reindexes the original fibre `tsum`
along this equivalence. Its proof uses the genuine integral bottom-row
representatives, the left GammaInfinity cosets and the positive
denominator condition. The signed row classification and the periodic
seed on that same quotient are included in the source verification.

Three source modules compile and replay independently under the fixed
native toolchain with the B26 arithmetic. The audit records the ordered
provider imports and the separate type and proof-value dependencies.
The remaining next stage is the actual mixed-fibre Fourier integral and
its summability. The complete mixed quotient pairing and signed spectral
trace remain open. No new frozen formula, S1 variant or numerical
certificate is accepted.
[Archived fibre Fourier consumer](https://github.com/UyNewNas/goldbach-formalization/blob/4b9d2e95b777634723f400450ac4fdd4e7c37509/ImbalancedChen/Part3InfinityZeroActualFiberFourier.lean#L218)
