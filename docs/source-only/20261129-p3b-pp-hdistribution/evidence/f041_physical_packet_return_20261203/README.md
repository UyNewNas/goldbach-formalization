# F041: actual rectangular physical packet return with one subpower budget

Baseline: `2fa140c07c8f93aca454ffecbff1df9719afc301`. Branch: `codex/line-b-m001-actual-s1-20261201`.
Phase I shared F041; frozen 1106 analytic appendix,
ana:packet-coefficient, ana:spectral-polynomial and
ana:returned-polynomial.

Root: `ImbalancedChen.Part3.M001.f041ActualBeta_signedPoissonBlock_return_physical`.

The previously verified full-cusp return retains the explicit packet
count and cutoff losses. This declaration instantiates the already
proved actual packet index subpower on the original occupied rectangular
W4 owner, with actualSquareE2Cutoff and actual signed beta. For a nonzero
coefficient the existing active source tuple and physical bounds give
Y <= x^31 and 2Y <= x^32 <= x^(32+kappa); the moving residue is bounded
by the same exponent. When every beta coefficient is zero the actual
block W is zero, so no spurious length cap is required. The uniform
cardinality bound is used with e=epsilon/4. A per-packet estimate with
K*x^e, the packet count and the Fourier budget use three copies of e;
2*eta <= e for eta=e/budgetOrder(J0). Thus the returned normalized
(24) and (25) nonzero-block squared estimates have Kc*K*x^epsilon
with the original eq24Cost and eq25Cost. The zero-mode term in the
returned polynomial is retained, but this declaration does not assert
the actual separate zero-mode estimate.

Reuse: f041ActualCoprimePacketIndices_subpower,
f041ActualBeta_signedPoissonBlock_return_of_fullCusp_packet_estimates,
f041ActualSquareE2Cutoff_polyCap, f041ActualBeta_eq_active,
f041BetaPositiveTuple_mem, f041BetaPositiveTuple_output,
source_output_bounds and the existing physical atom bounds.
No new independent spectral input or external theorem proof is added.

Remaining: the actual full-cusp per-packet geometric spectral estimate
with the uniform K*x^e loss, including all regular discrete/continuous
and exceptional contributions and their compatible classical inputs.
This is a conditional integration theorem, not closure of F041, F043
or hUpper. No full terminal dependency audit or CI was run.

Verification: Lean 4.33.0-rc1 / Mathlib
e4c91783ca8e6a7c693ae624ade32fd22d4e43c1. P2 targeted strict
compilation, root axiom audit and independent leanchecker replay:
task 8f589c38afd14216b5d479141a524f3f, exit 0,
92.746791580008 s, peak RSS 6717116416 bytes.
Commands (existing LEAN_PATH overlay):
```sh
lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/P3BM001ActualSquareE2W4PhysicalPacketReturn.olean ImbalancedChen/P3BM001ActualSquareE2W4PhysicalPacketReturn.lean
lean -j1 -DwarningAsError=true Audit.lean
leanchecker --verbose ImbalancedChen.P3BM001ActualSquareE2W4PhysicalPacketReturn
```
Root axioms: propext, Classical.choice, Quot.sound.
Source SHA-256:
`0b6d8493044d8117439fb0c6abd9174864f5f1304e5857d7da4b044ca019f0ab`.
First attempt ec602ec040b6452ba0c7f8cfbd032739 failed strict lint on
one ineffective push_cast; removal left the statement unchanged.
