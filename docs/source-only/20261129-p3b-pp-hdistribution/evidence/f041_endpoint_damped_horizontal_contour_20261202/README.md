# Endpoint-damped horizontal contour and completed zeta bound

The archived T04 endpoint-damped rectangle proves equality of the
vertical integrals with an exponential upper bound weighted by the
distance to the critical line. The Gaussian and its corner zero
control the two horizontal paths. The vertical convergence uses
the absolutely integrable profiles and a uniform constant bound
on the growing integration intervals.

The modified theta Mellin integral at the real strip endpoints
gives the required uniform bound on completed zeta away from the
poles. Both explicit polar terms retain their original signs.

The actual scalar strip bound and its assembly with the physical
Gram contour are separate obligations.

Each module was compiled with Lean 4.33.0-rc1 and Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1 with warnings treated as errors.
The receipts bind source, build log and local object. The independent
declaration audit records type and proof-value edges separately.

| Scope | Axiom roots | Project declarations | Modules |
| --- | ---: | ---: | ---: |
| horizontal_damping | 3 | 23 | 3 |

All audited roots use only propext, Classical.choice and Quot.sound.
F041 remains open at the actual spectral estimate.
