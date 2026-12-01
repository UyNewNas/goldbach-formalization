# M-001 actual signed nonzero E1 block

`exists_actualCross_nonzero_power_saving` applies the established physical Gevrey estimate to the half-open dyadic block of the actual literal Lambda. Zero rough coefficients are removed from the two slots and the sum over the original block is preserved exactly. The physical pair witness gives `d*r ≤ 4 Q₂ Q₃` on an active rough slot. The sharp divisor weight and primitive residue gate come from the original Lambda construction.

The theorem bounds the complete signed nonzero series, divided by `V`, by `C · U²/(2^j Q₁) · x^(−σ/2)`. The constants and scale threshold precede the atom and dyadic choices. `actualDyadicRetainedCrossE1` uses the same inverse-residue phase, cutoff and independent ordered alpha labels as the frozen finite frequency term. The window is `floor(10 log^5(x) · 2^j Q₁ 2^k / V)`; the zero frequency vanishes in the original mode definition. `exists_actualCross_retained_tail` compares the complete series to `V * actualDyadicRetainedCrossE1` using the explicit actual-carrier Gevrey tail envelope. [Frozen cross and E1 formulas](evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex#L194)

[Lean source](ImbalancedChen/P3BM001ActualCrossNonzero.lean)

## Verification

Job `0c0f4b27ce6945409f13bd7a03e41163` built fifteen missing providers from pinned Git blobs and compiled `P3BM001LiteralLambdaSharp`. Job `8fd76b15f0aa4a048ba37506b6af8750` exited 0 in 61.318 seconds under Lean `4.33.0-rc1`. It used `lean -j2 -M12000 -DwarningAsError=true`, audited all three public declarations, independently replayed the new module and both `Part3E1MediumPhysical` and `P3BM001LiteralLambdaSharp`, and repeated the focused target in `lake env`. The axioms were `propext`, `Classical.choice` and `Quot.sound`.

- Source SHA-256 `b2f40c35ef1c9fcec74602a35bdab4f5ce0c2d036724e69336878db3a0642955`
- Object SHA-256 `21e3b1cd05feb8d1a196fa9dded1109f726781cd29bdd8cf5402589146b72075`

The complete `ana:cross` requires the noncoprime restoration payment and final assembly with the separately proved zero-mode and exact-product estimates.
