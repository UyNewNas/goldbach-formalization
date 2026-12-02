# F041: actual independent rough owners through both Cauchy steps

This checkpoint continues calibrated mainline B from
`0d05056e9e036bb35a576eb6dc46576213dd7e88` on
`codex/line-b-m001-actual-s1-20261201`.

**New closed locked F formulas: 0. F041, F043 and hUpper remain OPEN.**

## Frozen source and exact scope

The source is `UyNewNas/chen-imbalanced-semiprimes`,
commit `b09e5791235ea2249ebc100db9d728251b276efa`,
`paper/release-20261106/en/analytic-appendix.tex`
(blob `7cf3bbb16cd8924565eb439e474e0674f04631da`).
The relevant labels are `ana:E3-bare-reduction`,
`ana:W2-definition`, `ana:first-Cauchy`, `ana:W3-definition`,
`ana:second-Cauchy`, `ana:W4-definition` and `ana:scale-substitution`.

The actual two copies of Lambda have independent smooth labels and
independent rough factors. Polarization alone does not put arbitrary
different dyadic supports into one common interval. This checkpoint
keeps the four intervals independent and proves the required rectangular
version of the manuscript's two Cauchy steps.

## Exact source-to-W4 chain

Write x=UV, R_i=2^(u_i.2), S_i=2^(u_i.1).
All coefficients, gates and inner sums below are the existing literal
objects attached to the admissible atom.

1. `actualSquareE3_prefix_eq_four_owned_W2` reconstructs the original
   bare prefix as its exact four signed upper-endpoint differences.
   Each endpoint uses the same finite Fourier period and envelope,
   then sums over both independent rough-owner pairs and both
   independent smooth labels. Every cross-owner term is retained.
2. `f041W2RoughSlice_eq_rectangularBlock` proves the actual finite
   reindexing, including signed f, the unique free n1 coordinate,
   congruence, reciprocal coprimality, original supports and zero extension.
   The full finite class is an explicit image used only for coverage;
   no cross-coprime class property is asserted for it.
3. `f041W2RoughSlice_first_cauchy` proves
   norm(W2slice)^2 <=
   132*U^2*log(x)/(Q^2*R1*R2*S1^2*S2) * W3_rect.
   Q is a positive integer lower bound on the actual q-cell endpoint.
   The old same-R,S block is recovered definitionally in that special case.
4. `f041W3RectangularBlock_le_smoothW4` groups the actual positive square
   by (b,c,f)=(n2*r1,n1*s2*r2,signed f). The original divisor multiplicity,
   W4 inner sum, smooth carrier, coprimality and both frequency signs
   are retained. The physical lengths are b <= 4*U*R1 and
   c <= 8*U*R2*S2.
5. The final `f041W2RoughSlice_le_smoothW4` consumes both steps:
   norm(W2slice)^2 <=
   K*x^epsilon*U^2*log(x)/(Q^2*R1*R2*S1^2*S2)
   * sum_{occupied rectangular B,C,F} actualSmoothW4.
   K is chosen before the atom and all moving labels.
   Its physical owner caps come from the actual nonzero slice.
   Zero slices are handled directly.

The smooth W4 sum is the previously defined `f041W4SmoothBlock`,
with S1 in its existing normalized inner coefficient.
This checkpoint does not replace it with an arbitrary bounded quantity.

## Actual endpoint and cutoff scales

Nonzero Fourier/upper weights preserve the original physical factor
carriers and the fixed d condition. Hence
Q2*Q3 <= d*s*r <= 4*Q2*Q3.
Two independently factored nonzero weights imply
R1*S1 <= 16*R2*S2 and R2*S2 <= 16*R1*S1.

For a same-d original occupied Lambda with w in dyadic k,
d*w <= 4*Q2*Q3 binds the original scale to each new endpoint slice:
2^k <= 16*R_i*S_i.
No new endpoint product is falsely assumed to remain in dyadic k.

`f041W2RoughSlice_cutoff_le_smoothCost` applies this directly at the
literal H=actualSquareE2Cutoff a j k. With Y=x^(1/log(log x)) and
H0(R,S)=Q1*R^2*S^2/V, it proves on each side

H <= 5120*Y^2*log(x)^5*H0(R_i,S_i).

The constant is exactly 20*16^2. The old same-product constant 320 is
not reused here. `f041W2RoughSlice_cutoff_scaleSubstitution` then
proves H <= x^epsilon*H0 on both sides with one threshold before
all atoms, labels and owners. It reuses the existing slow-growth budget.

The original occupied-Lambda premise is still explicit. A nonzero
expanded endpoint slice does not by itself prove that original premise.

## Verification

All six added sources have been compiled in pinned Lean 4.33.0-rc1,
Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.
The 22 named target axiom checks contain only
`propext`, `choice` (Classical.choice), and `Quot.sound`.
Each new module passed
`leanchecker --verbose ImbalancedChen.MODULE`.

The final actual W2-to-W4 consumer was compiled and replayed in
P2 job `539a77a2d5cf469fae56522b10da4198`, exit 0.
All final source bytes were compared with the actual compiled sources.
Exact source and object SHA256 values, targets, nine successful jobs,
commands and scope are recorded in `verification.json`.
Adjacent log files preserve the final tool output. `review.md`
records the independent mathematical correspondence review.

This is focused source compilation and new-module kernel replay relative
to the pinned imported environment. No full clean Lake build and no
fresh replay of all imports is claimed.

## Remaining mathematical work

The returned off-diagonal spectral estimate still needs instantiation
on the literal beta and arithmetic support. The diagonal and spectral
normalizations must be completed for the rectangular scales, using the
proved comparison of the two product scales. The previous same-R,S
`NormInsertion` does not by itself supply that rectangular step.

The owner counts, independent smooth labels, common Fourier envelope
and original E3/retained-error budgets then need their final global
assembly, including the original inactive-Lambda zero case.
These are remaining F041 obligations, so the parent formula remains OPEN.
