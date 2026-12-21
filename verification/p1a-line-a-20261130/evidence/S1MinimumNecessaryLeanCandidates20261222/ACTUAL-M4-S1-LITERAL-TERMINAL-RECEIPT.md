# Native M4 literal S1 terminal composition receipt

2026-12-22 Beijing. Native ARM64 Lean 4.33.0-rc1, pinned Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. The existing 30-module warm closure and D12 accepted object were reused. Initial task 5ed676f0253e429db3d1aa82f1269f32 built only three missing historical imports (AsymptoticTransfer bc12cbc4…, CurrentNumericalTransfer f9ca1327…, CurrentMainTheorem feb9f65c…) successfully, then failed one additive order lemma orientation at line 88 in the new terminal. Exact source-only correction d4682de0f49d690880641b3676cd3db10e8bc636 changes add_le_add_right to add_le_add_left; Git blob 29d96a0b2e03fb0327c453099aeef14521e55816, SHA256 9fb74d4ec83fb247fd37ee1f229a02016c13b9919ebdd5e4848ef6a5b51e0df8. Warm target-only task 51f85a66b943480c97310f47702495b1 succeeded; strict build and independent stock leanchecker, exact theorem type and three standard axioms verified below. No numerical Lean replay.

The new theorem's output is the literal eventual RealDb(3/4)≥singularNormalization/1000. It derives the D12 lower from eight explicit source-audited real group estimates and weakens the actual same-rho K1 log(4/3) bad upper using the explicit directed logarithm premise. Four separately exact externally certified numerical premises are stated. It does not assume the final theorem or the D12 bound. The eight actual group inputs plus same-rho actual upper are manuscript-specific source proofs whose individual instantiation in the kernel is not claimed. This is a **conditional Lean terminal** in an independently audited mixed proof package, not a standalone unconditional Lean theorem, nor a theorem with only primitive analytic inputs.

```text
9fb74d4ec83fb247fd37ee1f229a02016c13b9919ebdd5e4848ef6a5b51e0df8  ImbalancedChen/S1LiteralThreeQuartersTerminal.lean
        1.47 real         0.85 user         0.72 sys
          2771943424  maximum resident set size
                   0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
              217486  page reclaims
                   1  page faults
                   0  swaps
                   0  block input operations
                   0  block output operations
                   0  messages sent
                   0  messages received
                   0  signals received
                   0  voluntary context switches
                8438  involuntary context switches
         21002839458  instructions retired
          6614971785  cycles elapsed
           447343104  peak memory footprint
replaying ImbalancedChen.S1LiteralThreeQuartersTerminal
ImbalancedChen.S1LiteralTerminal.eventually_realDb_threeQuarters_ge_oneThousandth
  (hReserveNonneg : 0 ≤ ImbalancedChen.S1LiteralTerminal.baseReserve)
  (hSignedLedger :
    4 *
        (ImbalancedChen.S1LiteralTerminal.cCheap + ImbalancedChen.S1LiteralTerminal.baseReserve +
          ImbalancedChen.S1LiteralTerminal.baseReserve) ≤
      ImbalancedChen.S1Unpaired.signedEndpoint ImbalancedChen.S1LiteralTerminal.start
        ImbalancedChen.S1LiteralTerminal.u34 ImbalancedChen.S1LiteralTerminal.l5 ImbalancedChen.S1LiteralTerminal.l6
        ImbalancedChen.S1LiteralTerminal.u7 ImbalancedChen.S1LiteralTerminal.u8 ImbalancedChen.S1LiteralTerminal.u9
        ImbalancedChen.S1LiteralTerminal.u1011)
  (hDirectedLog : ImbalancedChen.S1LiteralTerminal.k1 * Real.log (4 / 3) ≤ ImbalancedChen.S1LiteralTerminal.q4)
  (hStrictMargin : 1 / 1000 < ImbalancedChen.S1LiteralTerminal.cCheap - ImbalancedChen.S1LiteralTerminal.q4)
  (hActualStarts :
    ImbalancedChen.S1Unpaired.LowerActual ImbalancedChen.S1LiteralTerminal.start fun N =>
      3 * ImbalancedChen.currentChenUpsilon1 N + ImbalancedChen.currentChenUpsilon2 N)
  (hActualU34 :
    ImbalancedChen.S1Unpaired.UpperActual ImbalancedChen.S1LiteralTerminal.u34 fun N =>
      ImbalancedChen.currentChenUpsilon3 N + ImbalancedChen.currentChenUpsilon4 N)
  (hActualL5 :
    ImbalancedChen.S1Unpaired.LowerActual ImbalancedChen.S1LiteralTerminal.l5 ImbalancedChen.currentChenUpsilon5)
  (hActualL6 :
    ImbalancedChen.S1Unpaired.LowerActual ImbalancedChen.S1LiteralTerminal.l6 fun N =>
      ImbalancedChen.currentChenUpsilon6 N ImbalancedChen.S1Unpaired.emptyDeletion)
  (hActualU7 :
    ImbalancedChen.S1Unpaired.UpperActual ImbalancedChen.S1LiteralTerminal.u7 ImbalancedChen.currentChenUpsilon7)
  (hActualU8 :
    ImbalancedChen.S1Unpaired.UpperActual ImbalancedChen.S1LiteralTerminal.u8 ImbalancedChen.currentChenUpsilon8)
  (hActualU9 :
    ImbalancedChen.S1Unpaired.UpperActual ImbalancedChen.S1LiteralTerminal.u9 ImbalancedChen.currentChenUpsilon9)
  (hActualU1011 :
    ImbalancedChen.S1Unpaired.UpperActual ImbalancedChen.S1LiteralTerminal.u1011 fun N =>
      ImbalancedChen.currentChenUpsilon10 N +
        ImbalancedChen.currentChenUpsilon11 N ImbalancedChen.S1Unpaired.emptyDeletion)
  (hActualSameRhoBad :
    ImbalancedChen.S1Unpaired.UpperActual (ImbalancedChen.S1LiteralTerminal.k1 * Real.log (4 / 3)) fun N =>
      ↑(ImbalancedChen.RealB (3 / 4) N)) :
  ∀ᶠ (N : ℕ) in Filter.atTop,
    Even N → 1 / 1000 * ImbalancedChen.singularNormalization N ≤ ↑(ImbalancedChen.RealDb (3 / 4) N)
'ImbalancedChen.S1LiteralTerminal.eventually_realDb_threeQuarters_ge_oneThousandth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
S1LiteralThreeQuartersTerminal-fix.strict.log 777 3c97cfa13885615e1b25fdedc9d2e71d7ee8be84b7356afc6de609b25a23b39c
S1LiteralThreeQuartersTerminal-fix.stock.log 56 434a80f781dcea4b90b40e01c4860786593436bbffbe6846806afc2c59f2d8a4
S1LiteralThreeQuartersTerminal-fix.axioms.log 2718 f2cea52260d5d240db07310db27710ab4c604c1ea1933d71c29f638881b582e5
AsymptoticTransfer.olean 210840 34bf4ca29753fe7cdc0256cc58a4a804c88e2d44f7b1f0f0cc10d584ce3af89d
CurrentNumericalTransfer.olean 411704 dba62ec9b9ec2cdeb604c994f146ea6969a0bcbfde67963e90bd95b40054e984
CurrentMainTheorem.olean 399400 ffceaf8aea007c1dbb6d020288e849847794e7e6aa10302b1ca6b9fd5b2537df
S1LiteralThreeQuartersTerminal.olean 79040 aee133bcc53aea2b5cd175150b1ed48735d2e4ec223d1afcfe0e570f56e59bd6
VERIFIED_LITERAL_S1_TERMINAL

```
