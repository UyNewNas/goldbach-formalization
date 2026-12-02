# Original continuous Poincaré pairing in the normalized frame

`ActualContinuousPoincarePairing20261110.framed_pair` gives integrability and identifies the actual quotient pairing with the original positive-height integral against `frameFourier`, with the original inverse-square height density and complex conjugation. It applies to every signed integer mode, every continuous compact radial profile supported at positive height, every original cusp parameter and any normalized frame.

The compact truncation proof of the established zero-mode pairing also holds for every signed mode. The support and bound of the original compact strip seed suffice for `framePoincare_memLp_two`. The truncated profile agrees throughout that support, so the established Fourier unfolding applies without a global square-integrability hypothesis on the native continuous profile. The original vectors and `original_eq_framed` come from `Part3OriginalPoincareFrame`.

| Goal | Direct consumer | Verified scope | Root status |
| --- | --- | --- | --- |
| F041 | `original_spatial_pairing` | Exact signed normalized-frame pairing and square-integrability of the compact physical seed | F041 open |

Validation used Lean 4.33.0-rc1 and Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`. The strict compile, two-root audit and independent kernel replay succeeded. The audit roots depend only on `propext`, `Classical.choice` and `Quot.sound`. The declaration graph records type and value edges separately. New frozen formulas closed and new numerical certificates both total 0.
