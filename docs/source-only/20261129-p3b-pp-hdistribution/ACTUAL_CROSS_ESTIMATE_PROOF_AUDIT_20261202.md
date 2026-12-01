# M-001 actual Gevrey cross estimate

`actualCross_fixedCutoff_real_log_saving` proves the frozen `ana:cross` bound for every real logarithmic accuracy `A`. The same result for natural `A` is `actualCross_fixedCutoff_log_saving`. Both use the original dyadic carriers, the common Gram term, and the finite signed Gevrey `actualDyadicRetainedCrossE1` with its original inverse-residue phase. [Frozen formula and signed E1](evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex#L184)

```text
‖S₂′ − M − V E₁‖ ≤ C_A V U²/(Y (log x)^A) + C_ε 2^k U x^ε
Y = Q₁ * 2^j
```

The proof uses the exact restoration split and the verified noncoprime and equality payments. The extra Gram density factor is absorbed by `z ≥ (log x)^(52+A)`. For an occupied block the reduction `D≤x`, `2^k≤4x` turns the Gevrey tail with `K=12` into `393216/x²`. Then `(log x)^A≤x`, `Y≤x²` and `VU²≥x` put the tail in the shared logarithmic budget. In the unoccupied case both signed Fourier sums vanish. The logarithmic constant precedes the choice of `ε`, and all constants and thresholds precede the choice of atom and dyadic indices.

[Lean source](ImbalancedChen/P3BM001ActualCrossEstimate.lean)

## Verification

Job `fc094553481c4f8f9a5f12f3ef356c11` exited 0 in 126.985 seconds on pinned Lean `4.33.0-rc1`. It compiled with `lean -j2 -M12500 -DwarningAsError=true`, audited both public declarations, independently replayed the new module and all four direct suppliers, and repeated the focused target under `lake env`. The two axioms reports contain only `propext`, `Classical.choice` and `Quot.sound`.

- Source SHA-256 `a852adb754eb578d44c2be1ef2a21c7eb1e7c6c92359cd4c71c07279ba922205`
- Object SHA-256 `05453206914fa7ce635574397ff9c31ca5d5105a8cf4dfc10b02c1a5e42f342c`

This proves the locked `ana:cross` estimate for the actual fixed Gevrey profile. The square term and the full M-001 assembly are separate remaining obligations.
