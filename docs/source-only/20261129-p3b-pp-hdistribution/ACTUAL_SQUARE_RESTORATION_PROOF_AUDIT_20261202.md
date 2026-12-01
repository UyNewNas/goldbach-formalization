# M-001 actual S3 single-equality restoration cost

The frozen analytic appendix at `b09e5791235ea2249ebc100db9d728251b276efa` restores either signed equality $mn_i=\mathfrak a$ after the clean-set deletions. `actualDyadicSquareRestoration` is exactly the equality term subtracted in `actualDyadicDispersionS3_eq_clean_restored_add_rejected_sub_exact`.

`squareRestorationLeft_count_le` fixes a factor pair on the original alpha and smooth m carriers. The exact pairs inject into the divisor antidiagonal of $|\mathfrak a|$. The other alpha label is in the same residue class modulo $\ell=qd$, with at most $2U/\ell+1$ possibilities. Positive separation and $m>0$ make the other shifted product nonzero. Its signed congruence forces the other rough label to divide the absolute shifted product. The same count applies to the other equality by swapping the two rough labels and the two alpha labels in the nonnegative sum.

With $Y=Q_1 2^j$ and $R=2^k$, `actualDyadicSquareRestoration_norm_le` proves the finite bound
$$
5(4U+Y)R\,H_\Lambda^2\,\tau(|\mathfrak a|)H,
$$
where $H_\Lambda$ bounds the two actual Lambda norms and $H$ bounds the divisor counts of the nonzero shifts. The final declaration `actualDyadicSquareRestoration_fixedCutoff_subpower` pays both bounds via `divisor_pow_subpower`. An occupied actual label has $dr\le 4Q_2Q_3\le 4x$, and the shifted product has absolute value at most $6x^{\max(1,1+\kappa)}$. The original scale reserve gives $Y\le U$ on occupied blocks. The result is $C U R x^\varepsilon$ for every positive $\varepsilon$, uniformly in the positive separation and the original admissible atoms.

## Carrier check

`P3BM001ActualRestoration.eventually_actual_M001_restoration_logAccuracy` estimates a zero-frequency Gram expression with the unfiltered `factorCarrier Q1`, whose rounded support is $[Q_1,2Q_1]$. The actual restoration uses $[Q_1/2,5Q_1/2]$ with the inherited filter $(q,|\mathfrak a|)=1$. Extending the support and inserting the primitive filter both affect the signed sum. The present estimate counts directly on the actual primitive smooth carrier and uses $qd\ge Y/2$ and $\#Q^*\le 5Q_1/2$. Transferring the earlier zero-frequency bound still requires a separate carrier argument.

## Verification

Proof base `466f04f62` and pinned Lean `4.33.0-rc1`, Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, goldbach `09b97db5764ade1246bfb77206baa1b124760958`.

- `P3BM001ActualSquareRestorationCount.lean` has source SHA-256 `a1c1d3771e9b2d619f40ed4846c30a5d2987a064eab9353b384bbdaa4a318139` and object SHA-256 `c180988766ba8f3a0d73f8bd0abbe7fddcf666da1585800fffac6f4ee0dfaa73`. Cloud Compile Private job `48deb4564bb74b199c72546ec962f8eb` completed with exit 0.
- `P3BM001ActualSquareRestoration.lean` has source SHA-256 `f5946d35ec6c31e40275e390a0178f55925548e2c367d2680229c72debc55c85`. Cloud Compile Private job `67292325e9de4abb85cdb8f6c8e10d1f` completed with exit 0 in 47.31 seconds. The exact consumer object SHA-256 was `e19bb2a7b8ae16e25cd7546580f758afc58f7cd0ad5467e2c6a279281ba9ab72`.
- Both jobs used `lean -j2 -M12000`, declaration-level `#print axioms`, independent target `leanchecker --verbose` replay, and a Lake target check. All five public declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.

The actual single-equality cost is established. The quantitative physical deletions, zero-to-full-Gram transfer, and nonzero E₂ spectral estimate remain open.
