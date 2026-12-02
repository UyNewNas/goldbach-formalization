# Original signed principal dilation Fourier coefficient

`ActualPrincipalOldformRemoval20261102r.completed_integer_fourier_eq_principalAmplitude` identifies the signed coefficient of the actual completed level-one Eisenstein family at dilation `k`. It holds for each `k > 0`, `r > 0`, `y > 0`, complex `s` and both signs. The radial factor is `2 * sqrt y * K_(s-1/2)(2πry)`. The amplitude is the original `sqrt k * normalizedDivisorAmplitude (r/k) s` when `k ∣ r`, and zero otherwise.

The proof uses the actual principal K Fourier series, its verified absolute convergence, and the published integer phase integral. The finite arithmetic step keeps the original divisibility gate and quotient frequency. The observation point is the current canonical `PrincipalRealPositiveC20261202.horizontalPoint`. The compiler receipt records the archived source slices and resolved current provider objects.

| Goal | Direct consumer | Verified scope | Root status |
| --- | --- | --- | --- |
| F041 | Actual ordinary continuous modes, principal branch of `incoming_infinity_mode` | Original signed principal dilation coefficient and amplitude | F041 open |

Validation used Lean 4.33.0-rc1 and Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`. The strict compile, three-root audit and independent kernel replay succeeded. The audit roots depend only on `propext`, `Classical.choice` and `Quot.sound`. The declaration graph records type and value edges separately. New frozen formulas closed and new numerical certificates both total 0.
