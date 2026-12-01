# M-001 auxiliary Siegel–Walfisz consumer

`exists_fixedCutoff_cauchy_E1E2_of_uniformAuxiliarySW` pays the primitive-q principal variance in the actual Gevrey Cauchy inequality. It consumes the original `UniformAuxiliarySW F C0` and `MediumAdmissible` predicates, with the same alpha coefficient, primitive mean and auxiliary coprimality conditions. The two signed retained modes and the exact-product subtraction remain in the resulting bound. [Frozen condition and variance use](evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex#L250)

The existing first-occurrence Heath–Brown family has a separate uniform estimate of order one in `P3BActualMediumFamily.exists_actual_medium_family_nonmodulus_licences`. The current check verifies the new consumer. An end-to-end replay connecting the canonical actual HB family to the new consumer remains pending. The old actual-family compiler receipt is recorded in the branch README.

[Lean source](ImbalancedChen/P3BM001AuxiliarySWConsumer.lean)

## Verification

Job `efa6cf74292f4d1d82cf728ca65dccbf` exited 0 in 31.105 seconds on pinned Lean `4.33.0-rc1`. It passed `lean -j2 -M12500 -DwarningAsError=true`, the public `#print axioms` check, independent `leanchecker` replay, and focused `lake env` verification. The declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.

- Source SHA-256 `4cbace8e6dfa5c1f4753729db1796e7b956f43ce225f4258548273481c4ec8ac`
- Object SHA-256 `d209947df4cefdbfc26236849b7da4fd95930115e4b90ba03e3760302d78394e`
