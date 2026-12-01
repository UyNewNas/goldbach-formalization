# Native variation on the actual retained E2 rectangles

The frozen proof splits the physical q-window on three scales before removing the slow phase by repeated partial summation. The source partition uses the exact natural intervals belonging to q-scales `Q/2`, `Q` and `2*Q`. Every original signed frequency, alpha slot and primitive q test is retained, with no added q coefficient. [Frozen analytic appendix](evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex#L412)

- `actualSquareRetainedE3FixedD_eq_sum_cells` is an exact finite partition of the native source, allowing empty cells.
- `exists_actualSquareE3CellSource_norm_le_barePrefixMax` discharges the actual positivity, coordinate widths, signed offset, residue range and physical Fourier cutoff for the native variation theorem. The comparison scale uses `20*D` and each actual `d` gives `20*D/d ≤ 20`.
- `exists_actualSquareRetainedCRT_norm_le_barePrefixMax` gives the original retained norm bound by `C * x^(5*kappa+eps) * sum_d (V/d) * sum_i prefixMax(d,i)`. Here `prefixMax` is the exact finite maximum of the original native bare subrectangles, with zero for an empty cell. [Lean declarations](ImbalancedChen/P3BM001ActualSquareE2Rectangles.lean)

## Verification

Cloud Compile Private 8e1da5a7 job `7bec150a15d04fa3a596d218c9e6d4b0` exited 0 in 52.771 seconds. The strict Lean `4.33.0-rc1` compile, three public `#print axioms` tests, independent `leanchecker --verbose` replay and fresh Lake environment target check passed. Each printed axiom set contains only `propext`, `Classical.choice` and `Quot.sound`.

- Source SHA-256 `b3e137c7cfa0e367c4eeee1ced6f1e5ce147c0c656af93261f0ee8a3fe1926bf`
- Lean object SHA-256 `a37e50cd7ee951b57ea82fbb3b21585a25d02925b7cbfa784b7b97b01468b268`

The spectral input still needed is a uniform estimate for the exact weighted bare-prefix maxima. The native variation bound multiplies those maxima by its proved loss. The existing scalar return lemmas consume the actual spectral packet cost. This checkpoint closes zero complete manuscript formulas.
