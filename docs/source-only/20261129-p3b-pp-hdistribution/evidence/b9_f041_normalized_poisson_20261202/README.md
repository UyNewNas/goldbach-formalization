# F041 normalized amplitude on the actual signed Poisson block

Base `72487af8b10991000dc386e371762f7db0128d19`, branch
`codex/line-b-m001-actual-s1-20261201`. The frozen input is
[`analytic-appendix.tex`](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex#L703-L721)
(blob `7cf3bbb16cd8924565eb439e474e0674f04631da`).
The result supplies the actual amplitude used before
`ana:packet-coefficient` and `ana:spectral-polynomial`.

`f041ActualBeta_signedPoissonBlock_eq_normalized` substitutes the compact
normalized amplitude in the actual sum on the signed beta carrier and
on one of the B8 common signed Poisson intervals. With `P=2^j`,
`A=|a|`, `u=|q.1|`, `z=q.2`, the chart uses
`Y0=4*pi*sqrt(A*P*Y)/(C*sqrt(Z))` and
`t=(4*pi*sqrt(A*n*u)/(c*sqrt(z)))/Y0`. At a magnitude `n`, the Fourier
argument is `(D/c)*(+n)` or `(D/c)*(-n)` as originally prescribed.
The exact outside scalar is `D*sqrt(Z)/(c*sqrt(z))`. The equality
uses the original coefficient, finite modulus bank and coprimality
gate, and the original signed complex Kloosterman term.

The two archived source modules were reused byte for byte from
`4b9d2e95b777634723f400450ac4fdd4e7c37509`.
`Part3ActualNormalizedSmoothF` (blob `bc098007a75d8607ba794eb3b51adc98ee44eb1b`)
provides the compact support in a fixed box, smoothness, and a uniform
weighted derivative mass for both physical signs.
`Part3ActualPoissonNormalizedFScalar` (blob `4fde3f50d4401a6fddc5ada8208889ac3a1d10d8`)
proves the exact chart identity and removes the residue magnitude from
the normalized amplitude. Their historical source-only headers are
preserved in the original bytes; the current compiler receipts are
in this directory. The only new mathematics here is the sum-level
attachment on the actual W4 data.

All three modules compiled and were independently replayed in the
pinned Lean 4.33.0-rc1 import environment with Mathlib
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.
Six theorem axiom reports contain exactly the three standard axioms.
The dependency graph expands 133 project declarations in 22 modules
with separate type and proof-value edges. These receipts cover the
three modules and reuse the prior receipts of imported suppliers.

F041 remains **OPEN**. The fixed-period Fourier separation on this
normalized amplitude, the summable coefficient/derivative cost, and
cusp and packet spectral transport with the actual regular and
exceptional estimates are the remaining inputs before the medium
return. This checkpoint counts zero new frozen formulas, S1 variants
and numerical certificate IDs.
