# B / S03 canonical H and original continuous packet integration review

Date: 2026-12-09 (Asia/Shanghai). Baseline verified by parent:
`235fefcc2d50d7fd536f92e18cf7e179d010798d`, authorized branch
`codex/line-b-m001-actual-s1-20261201`, 905 production entries.

## Bounded selection result

**ADMISSIBLE NECESSARY INTEGRATION, conditional on the unchanged original
Maass component and original raw H classical applicability.** The new
consumer should eliminate the former combined M+H relative-energy premise
from the private F041 application. It must actually invoke the accepted
canonical H packet theorem and accepted continuous theorem, then construct
the original `ClassicalInputs` and call its existing F041 root.

This does not pay the raw H classical applicability or the Maass packet
estimate. There is no full S03/F041/root closure. Scalar divisor absorption
is already supplied by `divisor_pow_subpower`; only its needed use and the
M+H positive-measure assembly remain to be connected. Do not start a new
divisor proof, Maass spectral construction, or external ABL proof.

## Four source reads

1. `Part3ActualHolomorphicPacketMeasure.lean`, accepted canonical source,
   Git blob `61e87ad47a5bee5bafbca628df41197dbe5d392c`.
2. `P3BM001ActualContinuousPacket.lean`, accepted canonical source,
   Git blob `0755680b8de97df99b65d2ad2ca58ecff4079dce`.
3. `P3BM001ActualMediumClassicalSpectralReturn.lean`, current pinned mirror,
   Git blob `3176576378d6e4c145794a96984889b78229c589`.
4. `P3BM001ActualSquareE2W4NativeClassicalLosses.lean`, existing pinned
   local source. Its arithmetic scale absorption is already consumed by
   the root and needs no modification or new use in this integration.

The old S03 consumer review and H-measure admission were read as existing
evidence, without new source search. The source budget is exhausted.
Absence statements below concern these inspected sources only.

## Exact original objects and next statement shape

Namespace: `ImbalancedChen.Part3.M001.F041Drappeau20261203`.
Use the already accepted definitions
`HolomorphicIndex N`, `holomorphicWeight N`, `holomorphicRow N`, and
`holomorphicMeasure N`. In particular H remains the full sigma family
`Σ j : ℕ, BasisIndex N (j+1)` of the original full Petersson bases.

For `z : ℕ+`, `N=z.val`, define only local notation for the literal original
Maass summand:

```lean
μM := Measure.sum fun v : M =>
  ENNReal.ofReal (1 / Real.cosh (Real.pi * t v)) • Measure.dirac (.inl v)
```

The exact existing `regularDiscreteMeasure t` is definitionally
`μM + holomorphicMeasure N`. Use the original `regularHeight`, `signedRow`
and `dephase`, with H specialized to those canonical definitions. Write
`C_V := spectralCut (regularHeight t (holomorphicWeight N)) V` and

```lean
P_A v := ∑ n ∈ J, b n * dephase s A N n *
  signedRow z RM (holomorphicRow N) true v (s * (A : ℤ) * (n : ℤ))
```

The Maass-only retained input is exactly the original component of the
registered packet bound:

```lean
(∫ v in C_V, ‖P_A v‖ ^ 2 ∂μM) ≤
  ((CM : ℝ) * ((N : ℝ) * A) ^ δ) * (A : ℝ) ^ (7 / 32 : ℝ) *
    (∫ v in C_V, ‖P_1 v‖ ^ 2 ∂μM)
```

It is not an additional H or combined-discrete energy premise. Preserve
the original `s=1 ∨ s=-1`, `1≤V`, `0<A`, `A.Coprime N`, arbitrary finite
`J`, same `b`, and `∀n∈J, 0<n ∧ n.Coprime A`.

For H, pass the precise existing low-level arguments to
`holomorphic_packet_integral_le`: actual submodules of `Forms N (j+1)`,
orthonormal bases, their mutually orthonormal complete union, normalized
dilations, their expansions in those bases, the original level-subpower coefficient bound
`Xi_N = Xi0 * (N : ℝ)^(δ/4)`, cardinality bounds by `N.divisors.card`,
divisor-bounded `lam`, and
the exact existing cusp-one ABL Fourier identity. No free row identity,
new energy bound, or integrability premise is needed or permitted.

## Uniform constant order and finite derivation

The useful public adapter shape is:

`∀ Xi0≥0, ∀ CM:ℝ≥0, ∀ δ>0, ∃ C:ℝ≥0, CM≤C ∧ ∀ z and all actual
spectral data/raw H facts/packets, (original Maass component) →
(original full regularPacket inequality with C)`.

Thus C is chosen before levels, bases, cutoff, arithmetic data, and packet
coefficients. Use the original subpower coefficient applicability, with
one `Xi0` fixed before all levels and weights and the exact bound
`‖ξ j a i d‖ ≤ Xi0 * (N : ℝ)^(δ/4)`. The actual existence of that
uniform subpower constant is still part of the unchanged classical
applicability obligation. An absolute coefficient bound uniform in N is
NOT required: that could be stronger than the cited original ABL input.
Call the accepted fixed-level H theorem with
`Xi_N := Xi0 * (N : ℝ)^(δ/4)`, whose nonnegativity is immediate.

Use the already verified
`ImbalancedChen.Part3.M001.divisor_pow_subpower` with `(r,epsilon)=(3,δ/2)`
and `(2,δ)`, obtaining positive D3,D2. Set
`CH=Xi0²*D3*D2`, `CD=max CM CH`, and obtain the final C from the existing
`regularPacket_of_discrete CD hδ.le`. Since N,A are positive, ordinary
nonnegative multiplication and real power identities give

`Xi_N² d(N)^3 d(A)^2 ≤ Xi0²*D3*D2*N^(δ/2)*N^(δ/2)*A^δ`

`= CH*(N*A)^δ ≤ CD*(N*A)^δ*A^(7/32)`.

The scalar identity uses `(N^(δ/4))²=N^(δ/2)`,
`N^(δ/2)*N^(δ/2)=N^δ`, and `Real.mul_rpow`; it is not a new
analytic estimate or a stronger ξ hypothesis.

The final factor is legal because A≥1. The accepted H theorem then gives
the required H component under the same enlarged scalar. Enlarge the
Maass scalar CM to CD by nonnegativity of its base energy.

Reuse the existing private
`regularPacket_memLp_of_sieve` (open-private access) on the original
`regularSieve` MemLp clause, for A and 1. Its norm-square integrability
restricts to the literal original Maass and H summands. Use
`Measure.restrict_add` and `integral_add_measure` to add their bounds;
no fresh positive-measure framework is needed. This proves precisely the
remaining discrete premise of `regularPacket_of_discrete`. Apply that
unchanged public theorem to incorporate the already proved actual
continuous packet with its original dt/pi measure and complete cusp sum.

No factor depending on J.card, basis cardinalities beyond the already
accepted divisor cube, number of weights, or cutoff V is introduced.
Strict δ>0 is available at the actual F041 root. The existing continuous
adapter's δ≥0 statement does not itself pay the level divisor cube at
δ=0, so the new adapter should not silently claim that endpoint.

## Concrete private acceptance consumer

Specialize H at every positive level to the existing canonical sigma
family, with its actual rows and even weights. Retain the other seven
original `ClassicalInputs` fields, the Maass-only input, and raw H
classical data. Select C before the arithmetic MediumAtom data. Fill
`ClassicalInputs.regularPacket` by the new theorem, preserve all original
other fields/constants, and call
`f041RestrictedMedium_of_classical_spectral_inputs`.

Required actual value-only paths include the application → new adapter
→ `holomorphic_packet_integral_le` → accepted complete-basis packet
comparison, application → new adapter → `divisor_pow_subpower`,
application → new adapter → `regularPacket_of_discrete` →
`continuous_packet_pointwise`, and application → original F041 root.
The original `ClassicalInputs.regularPacket` field should be constructed,
not used as an input to manufacture the Maass premise.

## Cost and preserved blockers

The H-measure module already imports the continuous module, which imports
the original consumer chain. All proposed mathematical suppliers are
present in the accepted parent workspace. Expected old source rebuilds:
0. Use one small production adapter and one private actual application;
strict compilation, independent kernel and actual value-path evidence
are required before accepting this proposal. No compile was launched in
this read-only review.

Before: combined M+H packet premise, raw H classical applicability,
original Maass packet and remaining seven fields.

After an accepted implementation: combined M+H premise and final CR
assembly paid by accepted H/continuous suppliers; raw uniform subpower H
classical applicability, original Maass packet and remaining fields
still explicit. Full F041/F043/hUpper/S1 and finite coverage increment 0.

The original eight-field source and `B_EXTERNAL_INPUTS.json` must remain
byte-identical. S2 remains deferred. This review itself adds no proof,
closure, compiled object or numerical coverage.
