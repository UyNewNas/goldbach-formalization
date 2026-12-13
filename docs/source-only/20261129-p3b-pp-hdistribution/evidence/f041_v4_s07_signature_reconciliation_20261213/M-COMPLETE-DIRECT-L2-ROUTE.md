# F041.M.complete — direct L² cusp-space route audit

Status: SOURCE_SUPPORTED_ROUTE_CANDIDATE / NOT_YET_FORMALIZED_OR_ACCEPTED.

## External source statement

Drappeau, *Sums of Kloosterman sums in arithmetic progressions*, §4.1.2,
printed pp.10–11 (PDF page 12):
https://drappeau.perso.math.cnrs.fr/documents/divtm-siegel.pdf#page=12

The source fixes an orthonormal basis B(q,χ) of Maass cusp forms, states
that its elements are automorphic, square-integrable on a fundamental
domain and vanish at the cusps, and states that the Laplacian has pure
point spectrum on the L²-space of cusp forms. It also records countability
and finiteness of the exceptional imaginary parameters.

V4 F041.M.basis independently records the same route: Drappeau §4.1.2,
ABL §3.2 (3.3) for the selected new/old block, and Pascadi §3.3 for the
spectral application. Its external dependencies are F041.ext01, ext03,
ext04. The theorem body of this classical spectral input is not to be
reproved in this project.

## Exact Lean target

The fixed target P23 is

`allFrameCuspSubspace z (NeZero.pos z) ≤
  (Submodule.span ℂ (Set.range (fun r => (hU z r).toLp (U z r)))).topologicalClosure`.

M.test now has a strict-compiled candidate proving that the left-hand
subspace is exactly the vectors whose physical zero Fourier coefficient
vanishes almost everywhere in every normalized cusp frame:
`v4_allFrameCuspSubspace_iff_zero_fourier_ae`.

The quotient/fundamental-domain isometry is already supplied by
`reducedProjection_measurePreserving`,
`reducedOrbitSection_measurePreserving`, and
`quotientL2ToReducedCarrier` in
Part3Gamma0QuotientConullTransport.lean. Therefore a natural direct route
is to define the classical L² cusp space by the all-cusps zero-constant-term
condition, identify it with K_z using M.test and the actual measure
isometry, and apply the external complete Maass basis there. The resulting
finite approximants transfer back to the same quotient U_j and preserve
their coefficients and norm errors.

## M.smooth dependency decision

The V4 M.smooth node itself says its right-convolution/right-K smoothing
bridge is needed only if the classical cusp space is defined as the closure
of smooth cusp vectors. Drappeau §4.1.2 phrases the spectral input directly
on the L²-space of cusp forms with pure point spectrum. Hence M.smooth may
be bypassed if the external L² cusp space is explicitly defined and matched
to the all-cusps zero-mode condition. This is a route optimization, not yet
an adopted DAG change. If the chosen external interface instead defines
the cusp space as a smooth closure, the registered M.smooth proof remains
necessary and must not be assumed.

## Remaining application obligations

- Bind the actual source basis at each level z to the same quotient functions
  U, original hyperbolic measure, and normalized cusp frames.
- Retain ABL's exact old/new block decomposition and the selected dilation
  identities; do not replace it by an arbitrary basis with matching norms.
- Prove hU and hMaassOrth in the same measure; hZero at every cusp for each
  actual smooth eigenfunction; hPDE and hu for the same U and eigenvalue.
- Identify the finite exceptional subtype and the tau(lambda) convention.
- Derive P23 from the external L² cusp basis completeness via M.test and
  M.section; do not infer P23 merely from U_j ∈ K_z.

## Build status

`V4MaassLogTest` strict compile PASS at
962fde526ed24f45f5923660ced33393601314c6 (Lean 4.33.0-rc1,
warningAsError, exit 0). Independent kernel replay task
16179fa6d1b143b7a48d7a79cffbceb8 is queued. Physical-height adapter and
the packaged equivalence remain pending strict compilation. No P13–P25
formal binding or hComplete acceptance is claimed.
