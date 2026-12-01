# M-001 actual Poisson zero term and Gram center

The frozen analytic appendix compares the zero coefficient `1/(ℓr·φ(ℓs))` with the common Gram center at lines 189–195. `actualCrossZero_eq_density` expands the exact Gevrey zero mode on the original dyadic carriers. It writes the two coefficients with the same two primitive alpha masses and the same `meanPairCoefficient`, so the scalar difference is `φ(ℓr)/(ℓr) − φ(ℓrs)/(ℓrs)`. [Frozen formula](evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex#L189)

The extra Euler product has exactly the primes of `s` absent from `ℓr`. For an active right coefficient, every such prime is strictly above the actual rough cutoff `z`. The density loss is nonnegative and is bounded by the number of these primes divided by `z`. This number is at most the divisor count of `ℓrs`. `actualCrossZero_sub_main_norm_le` uses the existing weighted divisor-moment estimate to give the bound

```text
(|V * ∫ ψ| / z) * 320 * (3 + log 8)^52 * U² * (log x)^52 / (Q₁ * 2^j).
```

[Lean source](ImbalancedChen/P3BM001ActualCrossZero.lean)

## Verification

Cloud Compile Private 8e1da5a7 job `c58081bf40ed42089fbf64edbc1f8558` exited 0 in 53.414 seconds with pinned Lean `4.33.0-rc1`. The command `lean -j2 -M12000 -DwarningAsError=true` compiled the module. All five public declarations passed `#print axioms` with only `propext`, `Classical.choice` and `Quot.sound`. The target passed independent `leanchecker --verbose` replay and a focused `lake env` check.

- Source SHA-256 `e94ae06029e913eaadb5fb3cb73133d740d92f04433bbc44b7e7b985b937b331`
- Object SHA-256 `54912d537ed4891c59bbbd5ff287f0e7bb41ae45fc7cd2b76bb38ea1f14827ae`

The comparison pays the zero term at the explicit rough-cutoff scale. The full `ana:cross` still requires combining the two restoration error bounds and the actual nonzero-frequency saving.
