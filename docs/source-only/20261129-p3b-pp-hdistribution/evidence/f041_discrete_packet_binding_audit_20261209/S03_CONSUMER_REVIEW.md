# Original S03 discrete packet: bounded read-only review

Date: 2026-12-09 (Asia/Shanghai). Active mainline B HEAD supplied by the parent:
`65b04d3f9cbd0ac8997a727aa02c3b760a91864b`.
Scope: the original F041 S03 Maass + holomorphic packet application, at the
unchanged eight-field `ClassicalInputs` contract. No compilation, remote
mutation, implementation, historical restoration, or S04 implementation.

## Finding

The next mathematical deduction in the manuscript is the finite oldspace
norm comparison in `PACKET_APPLICATIONS.md`, equation (2). It is not supplied
by the six modules inspected below. More importantly, none of them supplies
the actual finite oldspace decomposition and its ABL conclusions bound to
the same `M/H/t/k/RM/RH` used by the current consumer. The current generic
contract cannot imply these facts: its discrete rows are explicit arbitrary
parameters, and `regularSieve` only supplies an absolute energy estimate.

Therefore the actionable cut is currently **BLOCKED_AT_ACTUAL_OLDSPACE_BINDING**.
Do not introduce another assumption that already is the discrete packet
inequality. A conditional generic matrix inequality, without a demonstrated
actual-family value path, does not discharge the remaining source premise.

## Six inspected modules

1. Current `P3BM001ActualMediumClassicalSpectralReturn.lean`, blob
   `3176576378d6e4c145794a96984889b78229c589`, read from the existing pinned
   import mirror. The current unchanged-source index confirms that blob.
2. Accepted `P3BM001ActualContinuousPacket.lean`, read from
   the accepted source copy of the original `ImbalancedChen/` module. In particular the exact
   `regularDiscreteMeasure`, singleton `MemLp` supplier, integral assembly,
   and public `regularPacket_of_discrete`.
3. Current `P3BM001ResidueSubpower.lean`, canonical blob
   `86d461b20b3b40010f98dbddbae6ff3dcceafec1`, especially the public
   `ImbalancedChen.Part3.M001.divisor_pow_subpower`. The root rechecked the
   canonical bytes; the initial temporary copy only had an extra trailing
   blank line.
4. Historical `Part3OriginalRowOldformArithmetic.lean`, blob
   `0d1b57f9bcaa1f3fed5207a0443a2a167aaccd67`, from
   `docs/source-only/20261102-resume-30q/actual_spectral_energy/`.
5. Historical `Part3ActualCoprimePhysicalHecke.lean`, blob
   `3efe3d947a51c8d5cc77e77117ef18430ab086f8`.
6. Historical `Part3ActualClassicalHeckeMaass.lean`, blob
   `705908c84bf5979c8ec8b22d7ed0b524a0b6c377`.

The three historical module blobs are identified in the parent's yellow
indexes at `fa22a56829ee880404516a36d498ce27dcb32f92`, and were fetched by
their exact Git blobs. Their own headers mark them source-only/uncompiled.
This review does not upgrade those statuses. The six-module budget is now
exhausted; absence findings are bounded to this review, not repository-wide.

## Exact current consumer and missing premise

Namespace:
`ImbalancedChen.Part3.M001.F041Drappeau20261203`.

The accepted public `regularPacket_of_discrete` fixes one enlarged constant
before all levels and packets and proves the full regular packet from the
following remaining discrete premise. Write

```lean
let C := spectralCut (regularHeight (t z) (k z)) V
let LA v := ∑ n ∈ J, b n * dephase s A z n *
  signedRow z (RM z) (RH z) true v (s * (A : ℤ) * (n : ℤ))
let L1 v := ∑ n ∈ J, b n * dephase s 1 z n *
  signedRow z (RM z) (RH z) true v (s * (n : ℤ))
(∫ v in C, ‖LA v‖ ^ 2 ∂regularDiscreteMeasure (t z)) ≤
  ((CR : ℝ) * ((z.val : ℝ) * A) ^ δ) * (A : ℝ) ^ (7 / 32 : ℝ) *
    (∫ v in C, ‖L1 v‖ ^ 2 ∂regularDiscreteMeasure (t z))
```

Its original quantifiers remain: `z : ℕ+`, `s = 1 ∨ s = -1`, `1 ≤ V`,
`0 < A`, `A.Coprime z.val`, arbitrary `J : Finset ℕ`, the same
`b : ℕ → ℂ` on both sides, and
`∀ n ∈ J, 0 < n ∧ n.Coprime A`. The constant precedes every such datum.

The real consumption path is:

`hDiscretePacket` in the private application
→ `regularPacket_of_discrete`
→ the original `ClassicalInputs.regularPacket`
→ `f041RestrictedMedium_of_classical_spectral_inputs`.

The last consumer already inserts `A = |residue| * ν`, the composite sign,
the actual coprime carrier, and the original `z ≤ 2 Z` comparison. Those
applications must not be rebuilt.

## Already reusable / not a new mathematical project

### Level and multiplier divisor powers

The current public theorem has the exact type

```lean
divisor_pow_subpower (r : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    (n.divisors.card : ℝ) ^ r ≤ C * (n : ℝ) ^ epsilon
```

At a fixed `δ > 0`, use it with `r = 3, epsilon = δ` for the level and
`r = 2, epsilon = δ` for the removed multiplier. Together with
`Real.mul_rpow`, this directly pays

`Cξ² * d(z)^3 * d(A)^2 * A^(7/32)`
by a uniform multiple of `(z*A)^δ * A^(7/32)`.

This is reuse plus scalar multiplication, not missing analytic mathematics.
Strict `δ > 0` matters here: the original Maass Hecke exponent has already
used all of `A^(7/32)`. The accepted continuous component can use its spare
exponent with only `δ ≥ 0`; that does not extend the discrete derivation to
`δ = 0`. The actual F041 consumer's choice of δ is strictly positive under
its existing `σ > 0` and `κ ≥ 0` assumptions, as recorded in the source audit.

### Integrability and original positive measure

The accepted module already supplies finite-packet `MemLp` from the original
regular sieve's singleton application, and hence integrability of the
squared norm on every original finite height cut. It already defines the
unchanged Maass/holomorphic sum measure and combines it with the proved
continuous part, preserving all weights and cutoffs.

The generic `integral_sum_dirac`, `integral_add_measure`, indicator and
positive-sum formulas are available through the existing imports. A future
actual oldspace packet comparison only needs to be transported through the
given same-family partition. There is no need to rebuild a new measure
framework. The accepted assembly itself still assumes the relative
discrete bound; it cannot manufacture that bound from integrability.

## What the historical candidates actually prove

`OriginalRowOldformArithmetic20261102` proves:

- `original_index_coprime_abl_argument` on the historical actual carrier;
- `original_abl_argument_coprime_level`;
- `original_oldformExceptionalInteger_eq_one` for the literal supported
  part of `z / gcd(v*qf,z)`.

These are genuine ABL applicability facts. Its header explicitly excludes
Hecke identities, oldform norms and automorphic realization. Its terminal
quantifies historical `OriginalData/BlockKey/Row`, not the current arbitrary
`A,J,b` packet. Current S03 already carries the needed coprimality hypotheses;
restoring the whole historical carrier would add migration work without
supplying the missing norm comparison.

`ActualCoprimePhysicalHecke20261026b` proves exact commutation of literal
positive-height physical Hecke expressions at coprime positive arguments.
It does not state the Fourier removal identity, eigenvalue bound or an
operator norm comparison for the current rows.

`ActualClassicalHeckeMaass20261026b` proves preservation of the classical
Maass PDE, C2 regularity and quotient periodicity. Its `ClassicalMaass`
structure has `regular` and `equation` fields, not oldspace or ABL fields.
It supplies no orthonormal oldform basis, finite-place Hecke bound or
completeness needed by the packet comparison. Rebuilding this chain is
outside the minimal source application.

## Exact missing original-family binding

For each original Maass or holomorphic oldspace, the source application
needs the following data/conclusions of the already registered classical
source, on the same actual functions:

1. A complete finite orthonormal basis `e_g` of that oldspace and normalized
   dilations `f_d`, with the actual expansion
   `e_g = ∑ d, ξ_g(d) • f_d` and `‖f_d‖ = 1`.
2. The original Fourier functional evaluated on those actual vectors;
   both sides use the same arbitrary finite `J`, coefficients `b`, sign,
   normalization and cusp-one dephase.
3. ABL's dilation identity `LA(f_d) = λ_d(A) * L1(f_d)`, in the original
   `K = 1` / coprime domain, and the registered uniform bounds on ξ and
   on the actual Hecke multipliers.
4. The actual index identification with `M z` / `H z`, including constant
   `t` / `k` within each packet and its finite multiplicity bound by `d(z)`.

Only after that binding is available is the following finite deduction a
sound next implementation target:

`∑ g, |LA(e_g)|² ≤ D * (∑ g,d, |ξ_g(d)|²) * Λ_A² * ∑ g, |L1(e_g)|²`.

It uses finite Cauchy–Schwarz and the norm of a finite Fourier functional;
it does not reprove the cited ABL theorem. The basis normalization yields
`|L1(f_d)|² ≤ ∑ g |L1(e_g)|²`. The source then bounds the prefactor by
`Cξ² d(z)^3 d(A)^2 A^(7/32)` and transports it with the unchanged positive
spectral weight and cutoff. This comparison must be proved, not accepted as
another `hPacket` hypothesis.

The existing `ClassicalInputs.gap` is only the exceptional Laplace bound.
It does **not** imply the finite-place Hecke multiplier bound. Treating it
as such would silently change the original external-source boundary.

## Adjacent S04

The same finite oldspace inequality would be reusable at the same actual
exceptional basis. Its extra weight `W ^ tau(lambda)` is a nonnegative
packet-constant factor, including `W = 0` and `0 < W < 1`; the finite level
filter is a same-family restriction. This is a future shared adapter,
not authorization or a recommendation to implement S04 in this round.

## Terminal delta

`S1 / original F041 → F043 → hUpper | S03 hDiscretePacket |
regularPacket_of_discrete → original ClassicalInputs.regularPacket |
before: actual oldspace binding + finite packet norm comparison |
reuse: accepted continuous/measure assembly and divisor_pow_subpower |
verified new Lean progress: 0 | finite coverage: 0 |
after: same precise oldspace cut | root closed: no |
next: locate/instantiate the original same-family ABL oldspace conclusions;
do not introduce a replacement relative-energy assumption.`
