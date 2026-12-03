# F041: literal signed Poisson Fourier restoration to (24) and (25)

Baseline: `52606944abac32443317fcbdd85d31b42369cbf8`. Branch: `codex/line-b-m001-actual-s1-20261201`.
Phase I shared F041; frozen 1106 manuscript, analytic appendix, ana:spectral-polynomial and ana:returned-polynomial.

Root: `ImbalancedChen.Part3.M001.f041ActualBeta_signedPoissonBlock_return_of_mode_estimate`.
The exact geometric Fourier mode is the one in
`f041ActualBeta_signedPoissonBlock_hasSum`; no free replacement mode
or coefficient is introduced. With J0 fixed, the previously established
weighted coefficient budget supplies the threshold x0 and
eta=epsilon/budgetOrder(J0). HasSum.norm_le_of_bounded sums the actual
series with the same coefficient, common frequency interval, sign,
physical prefactor, and coprime packet masses. A uniform mode bound
with weight testWeight J0 (l 0) yields the normalized squared (24)
bound with constant K*x^epsilon. The existing
`f041ActualBeta_signedPoissonBlock_return_of_eq24` then supplies (25),
with its unchanged zero-mode allowance and additional cutoff factor
x^(2 eta).

Direct reuse:
- f041ActualBeta_signedPoissonBlock_hasSum
- actual_uniform_weighted_l1
- f041_occupied_signedPoisson_fourier_cost
- f041ActualBeta_signedPoissonBlock_return_of_eq24

The input mode estimate is still an explicit premise, not a proved
spectral inequality. Remaining: full physical geometric-to-spectral
identity/compatible classical inputs; regular discrete and marked
continuous transport, uniform packet and spectral constants/loss
absorption, and the actual mode inequality. No F041/F043/hUpper
or terminal closure; no new external theorem proof, axiom, or
placeholder. No expansion of the formula scope.

Verification: pinned Lean 4.33.0-rc1, Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. P2 targeted strict
compilation with the existing dependency overlay, named axiom
audit and independent leanchecker replay, task
0a145007fa80419d91041b35e41a0057, exit 0,
60.566371187 s, peak RSS 6646685696 bytes.
Commands (with the existing LEAN_PATH overlay):
```sh
lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BM001ActualSquareE2W4FourierReturn.olean ImbalancedChen/P3BM001ActualSquareE2W4FourierReturn.lean
lean -j1 -DwarningAsError=true Audit.lean
leanchecker --verbose ImbalancedChen.P3BM001ActualSquareE2W4FourierReturn
```
Root axioms: propext, Classical.choice, Quot.sound.
Source SHA-256:
`0d51b8da90e69c1bccb0a028b083c4156b5aac736e877a2cab1ef6ef71fa4df7`.
The first attempt needed the existing overlay's symlinks; the next
strict attempt reported only unused binder-name lint warnings in
the quantified statement, corrected by prefixing those binder names
with underscores. No statement or proof obligation changed. Full
root dependency closure/CI was not run.
