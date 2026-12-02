# Independent mathematical review — B / F041 independent rough owners

## Scope and result

This is a read-only mathematical and object-correspondence review of the six
modules listed below. The reviewer did not edit mathematical source and did
not run compilation or kernel replay. The root agent maintains the separate
compiler, axiom-audit and module-replay evidence.

**Result: no blocking mathematical issue found in the reviewed versions.**
The changes connect the actual signed prefix to independently owned W2
slices, then to the existing actual smooth W4 positive square. They do not
close the final calibrated F041 estimate. F041, F043 and hUpper remain OPEN;
the number of new closed manuscript root formulas certified by this review
is **zero**.

## Reviewed source versions

All mathematical modules are in namespace `ImbalancedChen.Part3.M001`.
The source SHA256 values identify the exact versions reviewed; the first
and fourth files were checked after their final local proof adjustments.

| Source | SHA256 |
|---|---|
| `P3BM001ActualSquareE2RoughOwners.lean` | `338008c22f2a934ac06dee323593f907b8f9063b521b92d5803ad05f919b3609` |
| `P3BM001ActualSquareE2RectangularCauchy.lean` | `6797d635d0bf93bef80f245a98588d767ab24df2d1e83901e64899d2b7f72bd0` |
| `P3BM001ActualSquareE2EndpointScale.lean` | `0574185f3461acd46d31fd7bc9de8ed3784059431490e1e2d43e1814eaa8fc87` |
| `P3BM001ActualSquareE2OwnedScale.lean` | `ee4751ee783a86011a36a539865f30ae0b911b8baf1550f303aa2e48603c894a` |
| `P3BM001ActualSquareE2RoughReindex.lean` | `5448c4db725078b3131ec23527b27edc68a3b28d6dea43988c14b57d35ec2bf2` |
| `P3BM001ActualSquareE2RectangularW4.lean` | `38cc8d46d08e90b335e6c5532ad2bbc9089d97f85610ede468e4adb56170a81d` |

Baseline repository commit:
`UyNewNas/goldbach-formalization@0d05056e9e036bb35a576eb6dc46576213dd7e88`.

The review directly read the frozen manuscript
[`analytic-appendix.tex`](https://github.com/UyNewNas/chen-imbalanced-semiprimes/blob/b09e5791235ea2249ebc100db9d728251b276efa/paper/release-20261106/en/analytic-appendix.tex),
commit `b09e5791235ea2249ebc100db9d728251b276efa`, around lines 430–585,
including `ana:bare-domain`, `ana:E3-bare-reduction`,
`ana:W2-definition`, `ana:first-Cauchy`, `ana:W3-definition`,
`ana:second-Cauchy` and `ana:W4-definition`. It also directly read the
baseline `P3BM001ActualSquareE2W2Cauchy.lean`,
`P3BM001ActualSquareE2W4Fiber.lean` and
`P3BM001ActualSquareE2W4Smooth.lean`, as well as the available local
Factors, Fourier, W2, W3Count and ScaleSubstitution sources.

## 1. Exact independent-owner decomposition

`f041RoughPairs_sum_owners` assigns each positive rough factor its unique
half-open dyadic owner using `Nat.log2`. The finite bank follows from the
actual individual physical support caps. `u1` and `u2` each contain two
coordinates, so the factors s1, r1, s2 and r2 retain four independent owners.
Both smooth labels p1 and p2 also remain independent.

`actualSquareE3_FourierPrefix_eq_owned_W2` is an exact finite-sum
rearrangement. It retains every cross-owner contribution and introduces no
same-owner premise. The common Fourier period, frequency and envelope are
unchanged. `actualSquareE3_prefix_eq_four_owned_W2` preserves the original
four-endpoint subtraction, including its signs and natural endpoints.
No triangle inequality is applied to that exact signed identity.

## 2. W2 normalization and rectangular first Cauchy

The normalized inner coefficient is the first side's actual
`S1 * lambda_s1 * e(s1*xi) / s1`. The corresponding outer coefficient
budget is

    1 / (Q * S1 * R1 * R2 * S2).

The rectangular outer-row count is

    132 * U^2 * R1 * R2 * S2 * log x.

Consequently the squared Cauchy prefactor is

    132 * U^2 * log x / (Q^2 * R1 * R2 * S1^2 * S2).

These exponents match both `f041W2RectangularBlock_first_cauchy` and the
actual-slice consumer `f041W2RoughSlice_first_cauchy`. Setting equal owners
recovers the old fixed block by definition; equality of owners is never
assumed for the actual independent decomposition.

## 3. Exact slice-to-row bridge

`f041W2RoughSlice_eq_rectangularBlock` constructs the actual finite
correspondence and applies `sum_bij_ne_zero`. Its checked components are:

- Signed nonzero f is encoded by its positive magnitude and a Bool sign,
  with inverse maps on the relevant carriers.
- The original outer rectangle is reconstructed from its only free
  coordinate n1; all other coordinates remain fixed at the original lower
  endpoints.
- Nonzero actual W2 coefficients supply the original clean gate and its
  support conditions.
- `f041W2Gate_modEq` supplies the d*|f| congruence.
- `f041W2Gate_coprime` supplies `(n2*r1).Coprime (n1*(s2*r2))` directly
  from the actual clean gate.
- `f041W2FullClass` is an explicit finite image of actual supports. It is
  used only to cover the original row pairs, not as an assumed cross-row
  coprime class.
- Enlarged carrier rows with zero coefficient are treated by the nonzero
  sum bijection; no nonzero original contribution is discarded.

Thus first Cauchy is applied to the actual independent-owner slice,
without a hypothetical reindexing premise or a same-owner premise.
Keeping the original independent outer coefficients and applying Cauchy
directly also avoids asserting an unproved polarization support identity.

## 4. Endpoint scale and actual cutoff binding

The new endpoint/Fourier rough product is not asserted to remain in the
original `dyadicCarrier k`. The scale comparison instead uses the actual
physical coefficient supports:

    d*w <= 4*Q2*Q3,
    Q2*Q3 <= d*s*r.

The first inequality comes from an original occupied Lambda at the same d;
the second comes from an actual nonzero new coefficient. They imply

    2^k <= 4*s*r <= 16*R*S.

The two independently factorized nonzero weights also yield

    R1*S1 <= 16*R2*S2,
    R2*S2 <= 16*R1*S1.

`f041W2RoughSlice_nonzero_factors` obtains the required actual coefficients
and occupied supports by going back through the exact Fourier-slice
identity. `OwnedScale` then consumes those witnesses at the actual-slice
level. It retains the separate original occupied-Lambda hypothesis and
does not infer it from a single nonzero endpoint slice.

The smooth cap for the original j also comes from that original Lambda.
The finite cutoff cost is correctly enlarged to

    5120 = 20 * 16^2.

The old constant 320 is not reused without its original same-product
witness. The subsequent uniform threshold first applies an epsilon/2
budget and then absorbs the remaining factor 16. Its quantifier precedes
all moving atoms, labels and owners.

## 5. Rectangular W3 to the actual smooth W4 square

The baseline `f041W3BlockInner_eq_W4Inner` holds for every row and does not
depend on equal rough scales. Reusing it with S1 therefore preserves the
same actual inner coefficient and arithmetic phase.

The product map remains

    (b, c, f) = (n2*r1, n1*s2*r2, signed f).

For a fixed signed key, the checked factor-label injection gives the
original multiplicity bound tau(b)*tau_3(c). Magnitude and sign are both
retained; no additional sign factor is lost. The occupied product blocks
are the actual image's log2 owners. The existing smooth carrier retains
both signs of f and the condition `(b,c)=1`.

The profile conditions are used exactly as declared: psi >= 1 on [1,2]
makes each original image weight at least one; global psi >= 0 permits
enlargement of the positive square. This step does not silently use
smoothness, derivative bounds or an upper bound on psi. Those remain
separate prerequisites of the later spectral estimate.

The enlarged W3 rows are not assumed to remain in actual rough supports.
Explicit owner caps first give

    b <= 4*U*R1,
    c <= 8*U*R2*S2,

and then b,c <= 32*x^3. With epsilon/6 in each of the two divisor bounds,
the combined scale exponent is epsilon. The constant K is uniform in the
atom, intervals and inner-frequency parameters as stated.

## 6. Terminal actual consumer

`f041W2RoughSlice_le_smoothW4` consumes the entire verified mathematical
route. It handles a zero slice directly using nonnegativity of the RHS.
For a nonzero slice, it extracts actual occupied rough pairs, invokes
`f041OccupiedRoughBlock_cap` to obtain the R1, R2 and S2 caps, and combines
the actual first-Cauchy result with rectangular W3-to-W4 completion.
Replacing K by 132*K is correct. No owner-occupancy or arbitrary
polynomial-scale premise is passed to the caller.

## Remaining mathematical boundary

The reviewed results do not yet establish the calibrated final F041
mixed estimate. The main remaining work is to return the actual W4
spectral and diagonal terms through the rectangular scale budget, use the
proved product-scale comparisons, and complete the original E3/global
owner, smooth-label and Fourier-envelope estimates. The old common-R,S
NormInsertion result cannot be applied to the rectangular situation
without the corresponding argument.

The final original bare-prefix estimate must still handle the case in
which the original Lambda block is identically zero, or reuse the
existing active-block machinery. A nonzero newly expanded endpoint slice
alone does not prove original Lambda occupancy.

## Verification boundary

This document records independent source and mathematical review, not an
independently executed compiler or kernel replay. The root agent separately
reported successful final compilation, five axiom prints and module replay
for the terminal RectangularW4 version in job
`539a77a2d5cf469fae56522b10da4198`, exit 0. The RoughReindex author separately
reported final compile job `927afab22baa44fa8e0325df373b97c1` and module
replay job `ae5fc4e0b62a4f5b880f1d03e06f6fa8`, both exit 0. The corresponding
raw logs, source hashes and exact verification scope belong to the root
agent's evidence bundle. This review does not claim a clean whole-project
build or an all-import fresh replay.

| Task | Review status |
|---|---|
| B: exact four-independent-owner global decomposition | Passed |
| B: actual slice to rectangular first Cauchy | Passed |
| B: original Lambda to endpoint scales and actual cutoff | Passed |
| B: rectangular W3 to actual smooth W4; actual-slice consumer | Passed |
| Blocking mathematical findings in reviewed versions | None |
| F041 root formula | OPEN |
| F043 and hUpper | OPEN |
| Newly closed manuscript root formulas certified here | 0 |
