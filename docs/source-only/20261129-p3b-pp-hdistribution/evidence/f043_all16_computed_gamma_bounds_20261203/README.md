# F043 computed ALL16 coefficients for the Medium interface

This is the coefficient part of the receiver for frozen 1106
`coef:prime-product-insertion` and the restricted Medium estimate.
`whole_cell_computed_gamma_control` controls the three precise factors
appearing in `whole_cell_computed_signed_PP_tensor`. The first two use
the original per-label convolution. The third has the entire original
small beta chosen by the total residual rank.

Within the marked word, and separately within the rough word, strict
order in the actual inner cells makes fine labels distinct. Across
the two words, the original shared cutoff separates the half-open
labels. Thus the original disjoint-letter factor bound applies to
every computed subsequence. Each of the three coefficients has
absolute value at most one. Every nonzero coefficient is supported
on integers coprime to the actual target N. For the attached group
this includes the original small Rosser factor, as well as the prime
factors of the third subgroup.

The two unit and coprimality clauses required of each gamma by
`MediumAdmissible` are now supplied on these actual computed groups.
The strict lengths, source-side SW and uniform summation including
the uncovered original remainder are separate input and proof steps.
F043 remains open.
