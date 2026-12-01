# M-001 actual cross equality restoration

The frozen analytic appendix at `b09e5791235ea2249ebc100db9d728251b276efa` restores the equality `mn = a` after rejecting the noncoprime part of the cross sum. This stage pays that exact equality term in `actualDyadicDispersionS2_eq_restored_sub_rejected_sub_exact`. It retains the primitive q carrier, the full `smoothMajorantCarrier a.V`, both original Lambda coefficients, the conjugated second alpha mass, and both smooth weights.

[P3BM001ActualCrossRestoration.lean](ImbalancedChen/P3BM001ActualCrossRestoration.lean) proves the direct finite bound with the single divisor factor of the signed residue. The pairs selected by the equality inject into the divisor antidiagonal of its absolute value. The one-bounded alpha and the smooth weight give a cost at most one per pair. The remaining coefficient weight is bounded by the previously proved one-label reciprocal-totient estimate, multiplied by the other literal Lambda.

With $D=2^j$, $R=2^k$, and $x=a.\mathrm{scale}$, the four divisor moments have orders $1,3,1,2$, giving the uniform bound
$$
80(3+\log 8)^{12} U R\,\tau(|\mathfrak a|)(\log x)^{12}.
$$
The final declaration `actualCrossExactRestoration_fixedCutoff_subpower` uses the fixed Gevrey cutoff and proves $C U R x^\varepsilon$ for every positive $\varepsilon$, with the constant and threshold chosen before the admissible atom and both dyadic labels. It uses `residue_divisor_pow_subpower` at the original `B` and logarithmic subpower absorption. The previously proved one-label norm and logarithm inequalities in `P3BM001ActualMeanBudget` are exposed for the cross calculation.

## Verification

Base `8e441b16c3fda1ad751c7b1d3cf8bc3c25203575`, Lean `4.33.0-rc1`, Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, and goldbach `09b97db5764ade1246bfb77206baa1b124760958`.

- Source SHA-256 for `P3BM001ActualCrossRestoration` was `699cdc146f5ebdc60428f6ef9ef09d53f2a9a318d1da893a484d92d8345a65d8`. The updated `P3BM001ActualMeanBudget` source SHA-256 was `4d78e9b3a60329280722fe962785254b747f62b1da8e8bae574ec225a24753e2`.
- Cloud Compile Private 8e1da5a7 job `045048cbbfc74ab8ab89c5218ed2cb14` exited 0 in 74.94 seconds and performed the exact builds with `lean -j2 -M12000`. The four new public declarations and the two reused helper declarations have only `propext`, `Classical.choice`, and `Quot.sound`.
- `leanchecker --verbose` replayed the exact restoration module and the rebuilt mean budget. The Lake target checks covered both and rechecked `P3BM001ActualMeanEstimate` with the rebuilt supplier. The restoration object SHA-256 was `f00fab1b3988004e1246d4e42ebb4080ca0a7a3ed7d34193a78ce3adc294ade6`.

The equality restoration cost is established. The rejected noncoprime part, the nonzero-frequency estimate, and the complete `ana:cross` and M-001 estimates remain open.
