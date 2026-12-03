# F043 boundary complement for the original signed singleton

The frozen 1106 `coef:tensor-identity` and `coef:prime-product-insertion`
fix the coefficient and its marked carrier for `eq:current-PP`.
`eventually_actual_joint_singleton_boundary_log_saving` bounds the
whole-cell complement on that carrier, using the adopted P1 E0/E1
mask, the original `jointPresievedSigma`, and
`jointSingletonSmoothWeight 3 N κ`. Its bound is
$D N/(\log N)^P$ for every natural $P$, on a mesh with
$m=\lceil(\log N)^J\rceil$. It is uniform in the trim parameter
and any further modulus filter, including the original BV cutoff.

The proof takes the five actual boundary alternatives from
`active_whole_cell_remainder_near_faces`. The region and
coarse-owner alternatives use the actual paired rectangle faces.
The affine rough-gate, rough range, and marked cutoff alternatives
restrict one coordinate in each slice. Summing integer reciprocals in
that coordinate costs a constant times the mesh width times `log N`,
plus the reciprocal of the minimum slot size. The other slots cost
harmonic sums. Totient supermultiplicativity and the existing
reciprocal-totient sum pay the original small factor. The previously
verified finite progression count converts the result into the signed
singleton estimate.

The inequality pays the complement in
`certified_wholeCells_partition_signed_error` for the actual signed
smooth singleton consumed by
`eventually_original_joint_upper_with_smoothSingleton`.
The retained-cell Fourier return, chart sum, and recombination across
the original BV cutoff remain open. This step closes zero frozen
formulas and uses zero new classical inputs or numerical certificates.

The P1 mask is pinned to its original C source. The compiler patch
adds explicit decidability and set membership types in the donor.
It preserves the mask coordinates, region definition, and theorem
statements.
