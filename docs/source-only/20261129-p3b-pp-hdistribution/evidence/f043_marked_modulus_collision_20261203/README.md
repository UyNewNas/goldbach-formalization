# F043 square-collision payment for marked modulus tensors

The mathematical target of this increment is the estimate labelled
`coef:collision` in the frozen 1106 coefficient appendix. It is used in
`coef:prime-product-insertion` on the way to `eq:current-PP`.

The Lean statement `eventually_marked_tensor_remove_squarefree` pays
the change in the full signed discrepancy when the global squarefree
condition is removed from the analytic modulus tensor. The finite mark
index may contain repeated complete moduli. All signed weights are
summed over their exact modulus fibres. Each mark retains its actual
complete modulus, its squarefree small factor and its marked and
residual rough factors. The residue and the coprime mean are identical
on both sides. The progression estimate includes the target diagonal
and pays the (+1) term even at a complete product equal to the target.

For a presieve (w=N^\omega), the proof bounds the difference by
(2C_\rho C_c(1+C)N^{1-\omega/4}) when the complete source scale is at
most (CN) and both coefficient bounds are at most their respective
fixed constants times (N^{\omega/4}). The same eventual threshold
gives arbitrary logarithmic accuracy over all such rows. The two
rough-square support modules reuse the existing Line C source
and correct its Lean elaboration. This increment adds no classical
distribution input.

The consumer is the marked coefficient expansion in
`coef:prime-product-insertion`, between the whole-box tensor
identity `coef:tensor-identity` and the unrestricted analytic
three-factor estimate. For C's ALL16 family, the physical consumer
`OriginalJointPresievedCompiler.original_joint_source_upper` uses
`jointSupport` and `jointPresievedSigma` in its `jointAP` term.
The tensor expansion must recover that actual coefficient on the
squarefree carrier before applying the collision estimate. This
increment discharges the analytic squarefree-removal error from the
stated support and coefficient bounds. The ALL16 whole-box signed
coefficient identity and full PP estimate remain open. F043 receives
no frozen-formula closure credit.
