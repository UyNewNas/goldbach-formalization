# Physical continuous coefficient normalization

The nonzero physical K kernel contains the exact prefactor
πˢ / Γ(s) after the common 2√y has been extracted. For the actual
critical parameter s = 1/2 + it, reflection and conjugation of
Gamma give its squared norm cosh(πt), including at t = 0.

For every actual positive denominator, the existing signed
geometric Fourier summand is expressed in the unit-width lower row.
The denominator is c√(w_g w_h). The second lower-row entry is
d√w_g/√w_h for the original residue d, so their ratio is d/(c w_h).
The same admissible finite residue set and signed n are retained.

These two identities identify the scalar factor and normalization
needed for the comparison with Pascadi (3.16). The continuation
of the arithmetic coefficient to the critical line and its
identification with the actual native coefficient are open.

Each module was compiled with Lean 4.33.0-rc1 and Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1 with warnings treated as errors.
The receipts bind source, build log and local object. The independent
declaration audit records type and proof-value edges separately.

| Scope | Axiom roots | Project declarations | Modules |
| --- | ---: | ---: | ---: |
| continuous_prefactor | 2 | 22 | 11 |

All audited roots use only propext, Classical.choice and Quot.sound.
F041 remains open at the actual spectral estimate.
