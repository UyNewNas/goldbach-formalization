# Actual S3 clean zero frequency versus the full Gram block

The frozen analytic appendix at `b09e5791235ea2249ebc100db9d728251b276efa` restores the full principal mean and centered variance after the clean CRT zero frequency. `eventually_actualDyadicSquareZero_fullGram_logAccuracy` proves this comparison on the actual primitive smooth q carrier and half-open d, r, and s carriers. The same fixed Gevrey profile supplies the q weights and $h_0=\int\psi$.

`actualSquareGram_block_eq_cover` expresses each signed Gram block as three closed-carrier blocks. The q cutoffs use scales $\max(1,Q_1/2)$, $Q_1$, and $2Q_1$ with disjoint half-open selectors. Every selector retains the inherited residue coprimality filter. The coefficient function is padded by zero at the closed d and r endpoints beyond the original half-open carriers. The equality holds for both the clean and full blocks.

`eventually_actualSquareGram_difference_logAccuracy` applies `eventually_finite_M001_restoration_logAccuracy` to each exact summand. On occupied blocks the original reserves give $Q_iD\le Ux^{-\sigma/2}$ and $R\le x$. Each $Q_i\ge Q_1/2$ costs at most two in the denominator, and summing three signed differences costs a factor six. Unoccupied blocks have zero Lambda coefficients. Together with `actualDyadicSquareZero_eq_cleanGram` and `block_full_eq_main_add_variance`, this yields

$$
\left|Z_{\rm clean}-(\mathcal M+\mathcal P)\right|
\le 6(9312\cdot3^{24}+160\cdot3^{7})\,V|h_0|\frac{U^2}{Q_1D(\log x)^A}.
$$

## Verification

Pinned toolchain Lean `4.33.0-rc1`, Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, goldbach `09b97db5764ade1246bfb77206baa1b124760958`.

| Module | Exact source SHA-256 | Cloud Compile Private jobs |
| --- | --- | --- |
| `P3BM001ActualSquareGramCarrier` | `5ad136e960b389168baf040ec2b874b897acbafcd2a6175c423f650f41cee776` | `39fa0875da504a13a034dcc313ac0a08` |
| `P3BM001ActualSquareGramComparison` | `cbd32e5125e0e4480fdac1b5f0e1980cd34ab8ff54cce93213dd59e50243323d` | `8b6175eda0c8499db89f34330c26500a` |

Both jobs exited 0 and performed pinned target compilation, declaration-level `#print axioms`, separate target kernel replay via `leanchecker --verbose`, and Lake target checks. The carrier and comparison object SHA-256 digests are `0eb2d7e76c7144c0ccf874801cec5bc3f276a4d2c55580c4e86509e1443c7bee` and `cef1f9105b077924f065ca44aad0ebba80f203e9d6204abf54d188fb689efdc8`. All ten public declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

The actual zero-to-full-Gram comparison is established. The physical cleaning costs and the E₂ spectral bound remain open.
