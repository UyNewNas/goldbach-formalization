# F041.M.measure / M.section — acceptance audit

Status: HISTORICAL_SOURCE_PRESENT / NOT_COMPILED_OR_ROOT_ACCEPTED / FULL_L2_EQUIV_MISSING.

## Existing source

`Part3Gamma0QuotientConullTransport.lean` (historical pin
e26103cd9bdf7b82f13f12c36c785e2d76ecde70) explicitly labels itself
SOURCE ONLY / UNCOMPILED / NOT_ROOT_ACCEPTED. It proves at source level:

- the reduced Gamma0 carrier differs from the original carrier by a null
  boundary set and preserves the original quotient pushforward measure;
- the reduced projection is a measurable embedding;
- its image in the quotient is measurable and conull;
- `reducedCarrierImageEquiv` is a measurable equivalence between the
  reduced carrier and the quotient image, with both inverse identities;
- measure preservation in both directions between carrier and image;
- `quotientL2ToReducedCarrier` and `reducedCarrierL2ToImage` as
  one-way L² linear isometries.

The prerequisite `Part3Gamma0CarrierMeasurableInverse.lean` and
`Part3Gamma0CarrierAESection.lean` are also marked SOURCE ONLY /
UNCOMPILED / NOT_ROOT_ACCEPTED. Therefore these are not yet accepted Lean
suppliers in the V4 build and must not be counted as compiled evidence.

## Exact missing M.section component

V4 M.section requires a global L² equivalence between the actual quotient
and the reduced fundamental-domain carrier. The source above currently gives
the quotient-to-carrier isometry and the carrier-to-image isometry, but does
not yet provide the final inverse map from image L² to quotient L² by zero
extension on the null complement.

Required construction:

1. For `F ∈ L²(reducedImageMeasure)`, define its quotient representative
   to be `F (reducedOrbitSection q)` when q is in the measurable image
   and 0 otherwise.
2. Prove measurability and MemLp using the measurable image, the section
   measure-preserving theorem, and conullness of the image.
3. Prove both inverse identities almost everywhere and preserve the original
   `carrierPushforward` normalization exactly.
4. Package the result as the needed linear isometry equivalence; do not claim
   the one-way `Lp.compMeasurePreservingₗᵢ` maps are already an equivalence.

## Consequence for F041.M

- M.measure's measure equality has a historical source proof but no current
  strict compile/kernel acceptance.
- M.section is not closed: the zero-extension inverse and global L²
  equivalence are still missing and unaccepted.
- M.complete must wait for the actual M.section equivalence and M.test
  zero-mode characterization, then transfer the same classical complete
  Maass basis to `allFrameCuspSubspace`.
- No P19–P23 signature is accepted merely because these source-only files
  contain a candidate proof.

This audit does not alter the V4 blueprint or introduce any new external
mathematical input.
