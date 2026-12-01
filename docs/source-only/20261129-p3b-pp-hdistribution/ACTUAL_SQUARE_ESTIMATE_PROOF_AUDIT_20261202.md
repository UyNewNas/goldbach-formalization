# Original S3 reconstruction at the fixed Gevrey cutoff

The frozen analytic appendix at `b09e5791235ea2249ebc100db9d728251b276efa` uses the physical clean zero frequency and the retained signed CRT frequencies to reconstruct the original double-deleted square. `actualDyadicDispersionS3_eq_fixedCutoff_components` preserves the original disjoint precedence of the rough, common-alpha, and near rejections and subtracts the clean equality correction once.

`actualSquareE2` is the original finite signed retained expression $\sum_d E_3(d)/d$. `actualSquareRetainedCRT_eq_V_mul_actualSquareE2` identifies the retained physical CRT term with $V E_2$ using the actual cutoff and signed frequencies. The native rectangular representation is already available through `actualSquareRetainedCRT_eq_nativeWeightedRectangles`.

The reconstruction chooses one separation $T=U/(\log x)^{\max(A,\mathrm{sep}_0)+24}$. This serves the pure near estimate and the clean-to-full Gram estimate at the same cutoff. The original $YR$ scale reserve pays the single-equality restoration. The verified absolute Gevrey tail pays the full-to-retained Fourier difference. The remaining source estimates are the original actual rough and common-alpha bounds.

`exists_actualDyadicSquare_fixedCutoff_log_saving` proves on the actual block

$$
\left\|S'_3-(\mathcal M+\mathcal P+VE_2)\right\|
\le C_A\frac{VU^2}{Y(\log x)^A}.
$$

The estimate is uniform in both original dyadic indices. The proof keeps the signed complex E2 term explicit. Its quantitative spectral estimate is a separate remaining input.

## Verification

Pinned Lean `4.33.0-rc1`, Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, and goldbach `09b97db5764ade1246bfb77206baa1b124760958`.

| Module | Exact source SHA-256 | Cloud Compile Private job |
| --- | --- | --- |
| `P3BM001ActualSquarePayments` | `c8a81ceeda0297106b68b06c68017b55fe024c98767127d2214c734dd9b8e8ae` | `fc2b72c0f80b4553a5c2a4092ea4fdeb` |
| `P3BM001ActualSquareEstimate` | `137daf290148662f13cf5314ebd5a2e98f2ef1c278737b8f6e0c5e760773ed29` | `7f5715b7758c4150b68d6ec1257f813e` |

Both jobs exited 0 after exact target compilation, declaration-level `#print axioms`, separate target `leanchecker --verbose` replay, and the Lake target check. The payments and reconstruction object SHA-256 digests are `f483f3208fa69faa0856173359ed029e80e98eca032d9ed7dbd82c3b8b15f42a` and `0fe2f22d38d8c0ed12fe0c2888e11cb9a32e1ea461bb206faddd99bc46c84be0`. The six public declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
