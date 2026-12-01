# The original global M-001 smooth-tail estimate

`exists_actualSmoothTailSignedError_log_saving` proves

$$
\left\|\mathrm{smoothTailSignedError}(a,z,y)\right\|
\le C_{A,B,\sigma}\frac{x}{(\log x)^A},
\qquad x=a.Ua.V,
\qquad z=x^{1/(\log\log x)^3},\quad y=x^{1/\log\log x},
$$

for the original signed modulus and product carriers in `MediumAdmissible`. The primitive progression on the original signed residue is paid by the proved short-divisor CRT estimate. The original coefficient grouping reduces the error to $Cx(\log x)^E$ times the positive reciprocal-divisor modulus sum with weight $\tau(\ell)^3/\ell$.

`eventually_smoothTailRankin_log_saving` splits the physical integer by its canonical smooth and rough parts. The finite tilted Euler product is controlled by the proved reciprocal-prime estimate and the ordinary harmonic divisor mean. The exact Rankin factor at the two manuscript scales is $\exp(-(\log\log x)^2)$. Choosing logarithmic order $E+A$ in the numerical estimate pays the initial $E$ powers and gives the original global smooth-tail error bound.

## Verification

Pinned Lean `4.33.0-rc1`, Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, and goldbach `09b97db5764ade1246bfb77206baa1b124760958`.

| Module | Exact source SHA-256 | Cloud Compile Private job |
| --- | --- | --- |
| `P3BM001SmoothTailRankin` | `c19d8055f5000d3ce81ae7ff557e41ce74d8f374c1b5340f260683d21ffb27db` | `780f438ac8a345ad840f81e7b8089f7a` |
| `P3BM001ActualSmoothTailLogSaving` | `4a65a8607a510e5d52c25bcb7dc478f63681d84e5945e925ab73337713e5ea29` | `867e2f08d9174d4d9805db9effbc6a91` |

Both jobs exited 0 after exact target compilation, `#print axioms`, independent target replay, and Lake target checks. The Rankin and signed-tail object SHA-256 digests are `6ffb1e48a2004f7266851ab98f3e4790cfa2ba6d3e0b631c5f223523d8d58849` and `eb3d8f95eb153fe569c7b798e79eaa59c24a23232bf7f03ada8cc465521303c4`. All seven public declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.

The original global smooth-tail source estimate is established. The actual HB SW instantiation and E₂ spectral estimate are separate obligations in the wider M-001 argument.
