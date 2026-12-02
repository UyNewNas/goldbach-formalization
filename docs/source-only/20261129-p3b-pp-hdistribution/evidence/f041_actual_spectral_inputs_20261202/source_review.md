# Source correspondence review

Reviewed by root at the final local source versions recorded in
`verification.json`. This is a source-level mathematical review, in
addition to the compiler/axiom/replay evidence recorded separately.

## Rectangular diagonal

- Original occupied Lambda yields both original j/k carrier bounds;
  the proof does not infer the original Lambda from a nonzero endpoint.
- Independent R1/S1 and R2/S2 remain independent throughout.
- The same actual rectangular occupied block gives B<=4UR1,
  C<=8UR2S2, F<=4U/Q1. The half-Q1 cell is explicitly paid.
- The raw diagonal budget is the literal actualW4Diagonal, with the
  same H,S1, endpoints, labels and frequency. Its polynomial cap and
  cutoff substitution come from the actual nonzero slice.
- Two epsilon/2 budgets are combined exactly. Multiplication by the
  rectangular Cauchy prefactor cancels R2*S2, returning D0(R1,S1)
  with finite factor 4*4*8=128. No comparability premise is needed
  for this diagonal cancellation.
- Uniform K and x0 precede moving atoms and labels.

## Actual beta and Poisson

- The beta-norm result has a separate independent source review in
  `owned_norm_review.md`. Its final source hash is recorded there.
- The reciprocal kernel is the one in the accepted actual beta
  expansion. The identity does not change coefficients or replace
  a signed beta by an arbitrary bounded object.
- The fixed bump has center 3/2 and outer radius 1, so its exact
  support fits [D/2,5D/2]. The existing coarser [D/2,3D] helper is
  not incorrectly used to cover a smaller carrier.
- On (z,c)=1 the unit condition on bz reduces to the original unit
  condition on b; on its complement the original reciprocal phase
  is zero. No arithmetic mask is discarded.
- The reused `Physical.finiteKernel_poisson` was read through its
  proof: it rearranges residues and the absolutely summable full
  Fourier series, with the positive m sign and factor D/c. The
  new identity applies that exact supplier at the actual scales.
- The new W4 consumer keeps the zero determinant separate, preserves
  both signs of nonzero y, and retains all Poisson m, including zero.
- The W4 smooth function is introduced as a majorant in
  `f041W2RoughSlice_le_smoothW4`. The existing dyadic cutoff satisfies
  its two exact premises by `dyadicCutoff_nonneg` and
  `dyadicCutoff_eq_one`; no identity with an outer E2 smoothing
  profile is claimed or needed at this step.

## Acceptance boundary

PASS for these source correspondences. No proof of the actual spectral
bound, common-block Bessel separation, rectangular spectral
normalization or global E2 return is asserted. The true spectral cut
is described in `spectral_supplier_audit.md` and the existing terminal
consumer in `terminal_audit.md`. All F-root counts remain unchanged.
