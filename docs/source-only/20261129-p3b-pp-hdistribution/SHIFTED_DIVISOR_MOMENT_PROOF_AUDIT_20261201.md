# M-001 shifted divisor moment on the signed cross progression

The frozen analytic appendix at `b09e5791235ea2249ebc100db9d728251b276efa` uses a translated progression estimate in the first rough common-factor removal in `ana:cross`. The relevant branch here is a prime (p) dividing the discarded product and the active rough label, with (p\nmid a). [Frozen analytic appendix](evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex#L184)

- `divisorMoment_le_short_divisors` proves the finite short-divisor majorant from the prime factor list, with explicit cutoff (B^2), order and constant.
- `shiftedDivisorMoment_coprimeProgression_le` turns it into a one-moment estimate by the pinned `card_product_modEq_le` and `sum_fouvryTau_div_le` declarations.
- `mixedShiftedDivisorMoment_multiples_le` uses Cauchy–Schwarz on the exact cofactor (v=kp). It retains the signed difference (a-v) and supplies the real (N/p) factor on the actual positive multiples. The floor cutoff and pointwise polynomial size bounds remain explicit.

[Lean declarations](ImbalancedChen/P3BM001ShiftedDivisorMoment.lean)

## Verification

Cloud Compile Private 8e1da5a7 job `1e9ac172f62b42ebabe27daf3dc49db5` exited 0 in 35.095 seconds with Lean `4.33.0-rc1`. The module compiled with `lean -j2 -M11000 -DwarningAsError=true`. All five public declarations were checked with `#print axioms` and each depends only on `propext`, `Classical.choice` and `Quot.sound`. `leanchecker --verbose ImbalancedChen.P3BM001ShiftedDivisorMoment` and a fresh target check in `lake env` both passed. The additional warm dependency sources were checked against pinned goldbach `09b97db5764ade1246bfb77206baa1b124760958`.

- Source SHA-256 `81f88619441d97e1c2ed9b14922494d40a39c33aff5d868b24048022eabe985a`
- Lean object SHA-256 `4eb69106fa4b6036972fc2c57ebc642e77fb5bd14e76b6806d45a00b12aa8f23`

The eventual scale choice for the actual dyadic block and the weighted sum over the right rough label remain separate proof obligations. This checkpoint closes zero complete manuscript formulas.
