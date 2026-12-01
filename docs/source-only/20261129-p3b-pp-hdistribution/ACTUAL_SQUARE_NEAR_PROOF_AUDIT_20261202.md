# M-001 actual S3′ close-pair rejection

The frozen `ana:clean-set` removes pairs with `|n₁−n₂|<T` after the two common-factor tests, with both exact products still deleted. `actualDyadicSquareNear` is that exact term on the original q, d, r, s, alpha and smoothed m carriers. [Frozen clean-set and error budgets](evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex#L211)

The original congruences force the common residue class of the alpha pair. Both signed shifts are nonzero by the deletion gates. Summing their rough divisors and using the symmetric square inequality reduces the norm to a single shifted product weight. The other alpha label contributes at most `4*T/Y+1` on the original primitive q,d block. Counting the remaining pairs by their product gives the exact bound `2*(4*T/Y+1)` times the verified off-diagonal mixed divisor moment of order eight. The lemma `actualDyadicSquareSum_norm_le_shiftedEnergy` retains a symmetric carrier condition for reuse by the common-alpha deletion.

`exists_actualDyadicSquareNear_fixedCutoff_log_saving` gives `8*C*V*U²/(Y*(log x)^A) + 2*C*x*(log x)^E` for every separation exponent at least `E+A). `exists_actualDyadicSquareNear_fixedCutoff_pure_log_saving` absorbs the unit term using the occupied block margin `Y≤U*x^(−σ/2)` and the eventual inequality `(log x)^(E+A)≤x^(σ/2)`. When the rough block is empty the exact signed rejection vanishes.

[Lean source](ImbalancedChen/P3BM001ActualSquareNear.lean)

## Verification

Private Cloud job `552375b96ccf4551a6693a32ff593e8b` exited 0 in 74.689 seconds on pinned Lean `4.33.0-rc1`. It passed `lean -j2 -M12500 -DwarningAsError=true`, the five public `#print axioms` checks, independent `leanchecker` replay of the new module and `P3BM001ActualSquareNearMoment`, and the focused `lake env` check. Axiom reports contained only `propext`, `Classical.choice` and `Quot.sound`.

- Source SHA-256 `a34d6b9057d5a61e4123fd8c2becae6478f00ee80625982b028595e201e196c5`
- Object SHA-256 `52bdf320df380f5a0bf43bee4a734f0a91a8593dddc2ccc68172b43ff969f925`

This pays the actual near rejection in `ana:clean-set`. The other rejection terms and the square nonzero-frequency estimate remain separate suppliers of the full M-001 inequality.
