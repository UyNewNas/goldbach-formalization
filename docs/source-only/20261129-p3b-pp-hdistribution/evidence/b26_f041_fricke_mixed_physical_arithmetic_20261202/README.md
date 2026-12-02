# F041 physical infinity-to-Fricke residue sum

The normalized zero-cusp matrix is the actual Fricke matrix at level $N$.
The determinant-gated residue subtype gives the physical phase sum at
positive denominator $d$. When $\gcd(N,d)=1$, it equals
$S_d(-n\operatorname{inv}_d N,-m)$. The noncoprime term vanishes.

The B15 instance uses the actual signed mark $h$ and the positive mark
$m$, with the original cusp level and coprimality gate. The existing
simultaneous sign reversal identifies that phase sum with
$e(-h/N)$ times the actual cusp-one matrix sum. The audit uses the same
Fricke chart and the literal B15 coefficient.

The two source modules compile and independently replay in the pinned
native B environment. The earlier partially restored arithmetic module
continues to supply its original definitions. The archived arithmetic
import is split to keep those definitions unique.

This closes the finite arithmetic input used by the actual mixed-fibre
Fourier pairing. The mixed quotient pairing, the physical scaled orbit
integral, and the signed spectral expansions still require verification.
No new frozen formula, S1 variant or numerical certificate is accepted.
[Archived mixed-fibre Fourier consumer](https://github.com/UyNewNas/goldbach-formalization/blob/4b9d2e95b777634723f400450ac4fdd4e7c37509/ImbalancedChen/Part3InfinityZeroActualFiberFourier.lean#L218)
