# B line M-001 finite actual S1 expansion

The locked analytic appendix at `b09e5791235ea2249ebc100db9d728251b276efa`, lines 176–181, uses the same principal Gram term in `ana:mean` and the later dispersion terms. This round proves its finite remainder identity, with the actual alpha and Lambda coefficients, the primitive first-modulus carrier, the original smooth m carrier, all dyadic d values, and both ordered rough indices. In each pair the joint coprimality test has modulus `q*d*r*s`, including when r and s share a prime. The s coefficient and s alpha mass are conjugated.

The exact statement is `ImbalancedChen.Part3.M001.actualDyadicDispersionS1_sub_main_eq` in [P3BM001ActualMean.lean](ImbalancedChen/P3BM001ActualMean.lean). It uses the original `dispersionC`, the finite squared-sum expansion `ImbalancedChen.Part3.complex_norm_sq_sum_eq_double_star`, and the existing `M001.mainBlock`, `M001.mass`, and `M001.gramCenter`. The scalar remainder at modulus N is the weighted coprime count less `mainMass * φ(N)/N`. The later fixed-profile estimate takes `mainMass = V * ∫ ψ`.

## Verification

Base `e417d577fc4a1bc96fce294367ee6978c095cb3e`, Lean `4.33.0-rc1`, Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`, goldbach `09b97db5764ade1246bfb77206baa1b124760958`. Cloud Compile Private 8e1da5a7 job `53b0827f7eae4170b166587995cafc59` exited 0 in 50.79 seconds.

- `lean -j2 -M12000 -o lib/ImbalancedChen/P3BM001ActualMean.olean ImbalancedChen/P3BM001ActualMean.lean` compiled the exact new source with SHA-256 `34a63a48bc561d64ee717b80b11b56c470b43d86f5c3fdab8da32f0f4983758a`. The final object SHA-256 was `b681414bea28dc3d5950e6531f3732483cd41fba68cb2408a102caf602b1b977`.
- `lean -j2 -M12000 AuditActualMean.lean` audited all three public declarations with `#print axioms`. The dependencies were `propext`, `Classical.choice`, and `Quot.sound`.
- `leanchecker --verbose ImbalancedChen.P3BM001ActualMean` replayed the target module against the pinned imports. `P3BM001GramRestoration` was freshly built from the source bound to SHA-256 `a6e491bf63563663af34a5011d2e1d64c514ce979c3717042cf4d1ab607ef740` and replayed separately. Its pre-existing linter warnings were recorded by the job.
- `lake env` with the verified dependency overlay reran `lean -j2 -M12000 --root="$dir" "$dir/ImbalancedChen/P3BM001ActualMean.lean"` successfully. The source scan and `git diff --check` passed.

One finite manuscript substep was verified. The fixed-profile scalar estimate, the weighted dyadic error payment, and the remaining analytic steps are required to close the full `ana:mean` estimate. This round closes zero production nodes.

## Fixed scalar coprime-count bound

`ImbalancedChen.Part3.M001.fixedCutoff_meanCoprimeRemainder_abs_le` in [P3BM001ActualSmoothMean.lean](ImbalancedChen/P3BM001ActualSmoothMean.lean) proves a bound (C\tau(N)), with one constant chosen before (V>0) and the positive modulus (N). The same `GevreyCutoff.cutoff` has the exact support needed for `smoothMajorantCarrier V`, and its zero-frequency coefficient equals the integral of the real cutoff. A zero-residue Poisson bound controls each sample sum over multiples of (d) uniformly in (V/d). The existing Möbius weight and density identities then give the coprime count and its exact principal term.

- Cloud Compile Private 8e1da5a7 job `c63412583b1d40a184ac393ba1de165b` exited 0 in 54.25 seconds. Source SHA-256 `5c5ff3a94b896cec30699e433920534f5831e39603c2d523946f72a60c55d7e8`. Object SHA-256 `ce0b46f1b02098f4d23f728c3e7ef27454a146558d1e1862a0e99f904c0286f4`.
- `#print axioms ImbalancedChen.Part3.M001.fixedCutoff_meanCoprimeRemainder_abs_le` returned `propext`, `Classical.choice`, and `Quot.sound`.
- `leanchecker --verbose` replayed the exact scalar target and separately replayed `Part3GevreyCutoff` and the pinned goldbach dependency `LiLiuPrereqFouvryCoprimeCount`. The target also compiled through `lake env` using the verified overlay. This replay did not rebuild the complete transitive dependency closure.
