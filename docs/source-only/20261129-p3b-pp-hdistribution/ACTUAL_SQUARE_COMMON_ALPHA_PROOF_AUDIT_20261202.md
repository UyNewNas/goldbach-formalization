# Actual S3 common-alpha payment and rough-modulus split

The frozen analytic appendix at `b09e5791235ea2249ebc100db9d728251b276efa` keeps the two signed exact-product exclusions during the `ana:clean-set` deletions. `actualSquareCommonAlphaRejected` is the actual common-alpha signed term from that partition, with the primitive smooth q carrier and original half-open dyadic carriers.

`actualSquareCommonAlphaRejected_norm_le_moment` dominates the actual term by a single mixed moment on the positive product window, with both original exact exclusions used in the shared energy lemma. A common prime $p>z$ gives the original alpha comparison class modulo $\ell p$. Factoring the actual q and d labels through the nonzero signed shift and gathering the product pairs gives

$$
2\left(\frac{4U}{Yz}+1\right)
\sum_{\substack{1\le v\le 5x\\v\ne\mathfrak a}}
\tau(v)^2\tau(|\mathfrak a-v|)^8.
$$

`exists_actualSquareCommonAlphaRejected_fixedCutoff_log_saving` applies the arbitrary mixed shifted moment, the original $Y/U$ power margin, and the rough cutoff's dominance of every fixed logarithmic power. This proves $O_A(VU^2/(Y(\log x)^A))$ for the common-alpha deletion at the fixed Gevrey cutoff.

`actualSquareRoughGate_prime_witness` classifies the separate actual rough-modulus deletion. An active right rough prime $p>z$ divides $s$. If $p$ divides $\ell$, the right shift is divisible by $p^2$. If $p$ is coprime to $\ell$, it divides $r$ and forces the original alpha labels into the same class modulo $\ell p$. Both exact-product exclusions stay in the input.

## Verification

Pinned Lean `4.33.0-rc1`, Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, and goldbach `09b97db5764ade1246bfb77206baa1b124760958`.

| Module | Source SHA-256 | Cloud Compile Private job |
| --- | --- | --- |
| `P3BM001ActualSquareCommonAlpha` | `7bdad8676625d2ddd87d0efb9c7c7d645d59f05c7f2955c915528a886ca38b09` | `7ea8069474db455798b5f3b831a0d64c` |
| `P3BM001ActualSquareRoughGate` | `3a675c6f92e04237e4fb26effde9924ab696b7343fcf5b6613705cba23165f2d` | `ef40d199dfb5425dbf30427f6fce4079` |

Both jobs exited 0 and performed the exact pinned target compile, declaration-level `#print axioms`, independent target replay, and the Lake target check. The common-alpha module uses the verified full `P3BM001ActualSquareNear` object `52bdf320df380f5a0bf43bee4a734f0a91a8593dddc2ccc68172b43ff969f925` and mixed moment object `ea214207e0e70b3221d1baecbb2f9ba92886358a5184f18a6bd1ed4cc7c9559f`. The common-alpha and rough-gate object SHA-256 digests are `774d48fe6875de86755b3c94ddc7c31fb6c4278898d64de28a9609554349a870` and `5684125edb66dfd910b92034a2fc09c9bd2073f83e505caa6bc56c2b8cbdda10`. All six public declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.

The common-alpha physical cost is established. The rough-modulus quantitative payment and the E₂ spectral estimate remain open.
