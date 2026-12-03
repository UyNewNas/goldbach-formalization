# F043 half-open dyadic factors on the computed ALL16 cell

The frozen 1106 `coef:prime-product-insertion` uses the restricted
Medium estimate on local dyadic factors. The three real coefficients
here are those of `whole_cell_computed_signed_PP_tensor` with the original
selected-mask or W occurrence assignment and the original per-label
normalization.

`actual_computed_active_support` derives the literal real endpoint of each
factor from its fine upper endpoints. The third endpoint includes the
entire common small-beta level. For that coefficient, uniqueness of the
small/rough factorization on a nonzero term identifies a nonzero
original beta factor, so its strict support bound applies.

`whole_cell_computed_dyadic_factors` reconstructs each function exactly
from the half-open dyadic pieces. Its active pieces have factor-carrier
membership, unit bound, target coprimality and a lower dyadic length at
most the original endpoint. This validates the modulus-side support and
normalization required by the Medium receiver on these same coefficients.

The actual numeric inequalities at the complete source scale, the
source-side Siegel--Walfisz licence, and the uncovered original
remainder still need to be connected. F043 remains open.
