# M-001 shifted divisor moment on the signed cross progression

The frozen analytic appendix at `b09e5791235ea2249ebc100db9d728251b276efa` uses a translated progression estimate in the first rough common-factor removal in `ana:cross`. The relevant branch here is a prime `p` dividing the discarded product and the active rough label. The primitive gate implies that `p` does not divide the signed residue `a`. [Frozen analytic appendix](evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex#L184)

- `divisorMoment_le_short_divisors` proves the finite short-divisor majorant from the prime factor list, with explicit cutoff `B^2`, order and constant.
- `shiftedDivisorMoment_coprimeProgression_le` turns it into a one-moment estimate by the pinned `card_product_modEq_le` and `sum_fouvryTau_div_le` declarations.
- `mixedShiftedDivisorMoment_multiples_le` uses Cauchy–Schwarz on the exact cofactor `v = kp`. It retains the signed difference `a - v` and supplies the real `N/p` factor on the actual positive multiples.

[Lean declarations](ImbalancedChen/P3BM001ShiftedDivisorMoment.lean)

## Finite checkpoint verification

Cloud Compile Private 8e1da5a7 job `1e9ac172f62b42ebabe27daf3dc49db5` exited 0 in 35.095 seconds with Lean `4.33.0-rc1`. The module compiled with `lean -j2 -M11000 -DwarningAsError=true`. All five public declarations were checked with `#print axioms` and each depends only on `propext`, `Classical.choice` and `Quot.sound`. `leanchecker --verbose ImbalancedChen.P3BM001ShiftedDivisorMoment` and a fresh target check in `lake env` both passed. The additional warm dependency sources were checked against pinned goldbach `09b97db5764ade1246bfb77206baa1b124760958`.

- Source SHA-256 `81f88619441d97e1c2ed9b14922494d40a39c33aff5d868b24048022eabe985a`
- Lean object SHA-256 `4eb69106fa4b6036972fc2c57ebc642e77fb5bd14e76b6806d45a00b12aa8f23`

## Actual scale and right-slot estimate

`eventually_actual_cross_mixedShiftedDivisorMoment_le` supplies `C * (x/p) * (log x)^A` on the original positive product window and on every active right rough label. The prime cutoff and the residue coprimality follow from the original admissibility and literal Lambda. The short divisors use `H = floor(x^(delta/4))` and the polynomial cap follows with an integer exponent fixed before the atom. `dyadicDivisorSquareMoment_multiples_le` gives the accompanying right rough divisor square moment with factor `8 * 2^k / p` and the cube of `1 + log(2 * 2^k)`.

Cloud Compile Private 8e1da5a7 job `c7be2a3fcb5743148c40ce3ebf76681c` exited 0 in 48.901 seconds. The strict compile, the axiom audit of the generic eventual theorem and both actual results, the independent replay and the fresh Lake environment target check all passed. Each of the three printed axiom sets was `propext`, `Classical.choice` and `Quot.sound`.

- Source SHA-256 `49b0aadcb3e677058e511f1da010f346fdce83d8222e4826a61b69eb6a2e6ad3`
- Lean object SHA-256 `c93f7939e239d7f6ef204bc991369918f114b85375036c9e2574ea20451f9163`

The remaining proof must connect these two moments to the norm of the original complex rejected term and sum the reciprocal-prime square tail. This checkpoint closes zero complete manuscript formulas.
