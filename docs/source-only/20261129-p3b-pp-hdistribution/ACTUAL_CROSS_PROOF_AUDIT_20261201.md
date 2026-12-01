# M-001 actual S2′ finite restoration

The frozen analytic appendix at `b09e5791235ea2249ebc100db9d728251b276efa`, lines 184–195, first removes the noncoprime part `(m,s)>1` with the exact equality still deleted, then restores `mn=a` to use a full progression. [Frozen analytic appendix](evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex#L184)

- `ImbalancedChen.Part3.M001.actualDyadicDispersionS2_eq_crossSum` expands the actual S2′ into the original signed congruence with the smooth m sum innermost. Both rough labels, the literal Lambda coefficient, the right totient divisor and the conjugated alpha mass are retained.
- `ImbalancedChen.Part3.M001.actualDyadicDispersionS2_eq_restored_sub_rejected_sub_exact` subtracts the noncoprime part with the exact product still excluded, then subtracts the exact product from the full progression. On active rows the original primitive q carrier and `mediumAdmissible_literalLambda_coprime` supply reducedness at `q*d*r`, so the congruence forces coprimality at `q*d`.

[Lean declarations](ImbalancedChen/P3BM001ActualCross.lean)

## Verification

The published B parent is `4efa111e3`. The module imports the existing `P3BM001CauchyVariance` and `P3BM001GramRestoration` providers from the pinned overlay. Cloud Compile Private 8e1da5a7 job `5e3f8bedb8d3437f832cf2dc78be65e2` exited 0 in 38.522 seconds under Lean `4.33.0-rc1`. The job compiled the exact source via `lean -j2 -M12000 -DwarningAsError=true` and checked both targets with `#print axioms`. Each target depends on `propext`, `Classical.choice` and `Quot.sound`. `leanchecker --verbose ImbalancedChen.P3BM001ActualCross` replayed the module, and a second target invocation in `lake env` passed.

- Source SHA-256 `7d5a5efbc0ad9bd74ff335ba3cce9d1eca7ce30703e324168199d6acf8e83794`
- Object SHA-256 `19669b1de13704b53c31668b6a3a92d2fffa689b9761a88951b879d2372db6a0`

## Gevrey Poisson connection

- `actualDyadicCrossSum_restored_eq_physicalSameCutoffS2` identifies the restored sum with the original `physicalSameCutoffS2FixedD` on the same `q,d,r,s,n,m` carriers. The proof expands the conjugated primitive alpha mass into the second independent alpha index.
- `actualDyadicCrossSum_restored_sub_zero_eq_full` uses `physicalSameCutoffS2FixedD_sub_zero` on those carriers. The resulting signed Fourier series uses the same fixed Gevrey profile as the original samples and retains the exact zero term.

[Poisson connection](ImbalancedChen/P3BM001ActualCrossPoisson.lean)

Job `b92f1d4ae0844a30893fc2341eecaac8` built 52 missing provider modules from pinned Git blobs through `Part3E1PhysicalTail`. Follow-up job `2b9de0035b314b0abd097d3e6f49922b` exited 0 in 36.487 seconds with warning-as-error compilation, both public axioms audits, `leanchecker` replays of `Part3E1PhysicalTail` and the new target, and a successful focused `lake env` check. The audits again showed `propext`, `Classical.choice` and `Quot.sound`.

- Source SHA-256 `8f889617bf6c1328a46d4ef6703f06f5439eb8106189e80f1211fb389cb5f11b`
- Object SHA-256 `be1399da3f049db5f11342ed02b122a8287f958880d4e08c191600cd39deb366`

The two correction bounds, the comparison of the restored zero term with the common Gram term, and the power saving on the actual Fourier block remain open. This round closes zero complete manuscript formulas.
