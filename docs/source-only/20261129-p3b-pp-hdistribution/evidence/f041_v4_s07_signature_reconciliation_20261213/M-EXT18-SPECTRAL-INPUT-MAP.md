# F041.M — EXT18 spectral input boundary and P13–P25 application map

Status: EXTERNAL_BODY_EXCLUDED / APPLICATION_BINDING_RETAINED.
This is a scope correction, not a proof or acceptance receipt.

## Controlling frozen-scope record

The retained EXT18 entry in EXTERNAL_INPUTS.json (source snapshot
b09e5791235ea2249ebc100db9d728251b276efa, lines 925–974) concerns Pascadi
Proposition E: it excludes the Kuznetsov formula body and reproof of the
underlying automorphic spectral theory, while retaining the manuscript's
actual-kernel-to-trace application, test-function and convergence
hypotheses, the R^M/R^H/R^E normalization at level z and cusps infinity/1,
conjugation and both signs, and Cauchy on the same positive measure.
The Maass basis itself is separately registered in V4 node F041.M.basis,
whose external dependencies are F041.ext01, ext03 and ext04 (Drappeau
§4.1.2, ABL §3.2 (3.3), Pascadi §3.3). These are named classical inputs;
no new Lean axiom or reproof of their theorem bodies is authorized.

Therefore do NOT reprove the existence/completeness theorem for the
classical Maass cusp spectrum or rebuild automorphic spectral theory.
However, **F041.M.complete remains an internal adapter obligation** in V4:
the external classical basis is complete in the classical cusp space, while
Lean's K_z is defined as the annihilator of all physical zero-mode seeds.
V4 must prove that these spaces match through M.test and M.smooth, then
transport the classical finite approximants back through M.section.
The external theorem supplies the classical basis; it does not by itself
discharge the actual quotient inclusion K_z ⊆ closure(span U).

## Mapping to the original signature IDs

The original 81-ID lexical map is at commit
09e469b183a7383274c90c008704aa498eccb7ba. For its P13–P25 block:

- P13 JMaass: countable index family for the actual Maass cusp eigenfamily.
- P14–P16: countability and measurable-space/singleton scaffolding for that family.
- P17 eigenvalue: actual Laplace eigenvalue attached to each basis member.
- P18: finite exceptional subtype, to be identified with the exceptional part
  of the source's discrete spectrum under the stated spectral gap.
- P19 U: the actual quotient representatives of the source's Maass cusp
  forms, with the same level and cusp scaling.
- P20 hU: their L2 realization in the manuscript's quotient measure.
- P21 hZero: zero constant term/cuspidality at every normalized cusp.
- P22 hMaassOrth: orthonormality in the same L2 measure.
- P23 hComplete: completeness in the actual cuspidal subspace.
- P24 hu, P25 hPDE: smoothness and the actual eigenfunction equation
  required by the existing Fourier-row supplier.

The classical spectral input supplies the existence of a complete
orthonormal Maass cusp eigenfamily and its eigenfunction properties.
Drappeau §4.1.2 states that the Laplacian has pure point spectrum on the
L²-space of cusp forms and fixes an orthonormal basis of Maass cusp forms
(printed pp.10–11; https://drappeau.perso.math.cnrs.fr/documents/divtm-siegel.pdf#page=12).
The application still has to show that the source's basis is represented
by the exact quotient functions U, measure, scaling matrices, eigenvalue
convention and cusp frames used by Lean. Do not replace that with an
arbitrary family satisfying the same inequalities.

### M.smooth — conditional bridge, not automatic

V4 lists M.smooth between M.test and M.complete, with right-translation
convolution and right-K averaging. Its own check says this bridge is needed
only if the classical cusp space is defined as the closure of smooth cusp
vectors. The cited Drappeau statement is phrased directly for the L²-space
of cusp forms with pure point spectrum. Hence there is a possible shorter
route: define the classical target as that L² cusp space (whose cusp
condition is vanishing constant term at every cusp), use M.test to identify
K_z with that condition, and use the external complete basis there. This
would make M.smooth unnecessary. Do not silently remove the V4 dependency:
first record the exact L² cusp-space definition and verify it matches the
M.test condition under the actual quotient measure and cusp frames. If the
chosen classical interface remains a smooth-closure space, M.smooth must
be proved as written.


## P13–P25 supplier status, by exact binder

| ID | Exact role | Source / Lean supplier | Remaining application check |
|---|---|---|---|
| P13–P16 | countable Maass index and measurable singleton structure | Drappeau §4.1.2 countable basis; choose an explicit countable index | fix one enumeration per level z; no arbitrary reindexing between cusp frames |
| P17 | eigenvalue attached to each basis vector | Laplace eigenvalue in Drappeau §4.1.2 | match Lean's sign convention for `-(y²(∂xx+∂yy))` and the stored `eigenvalue` |
| P18 | finite exceptional subtype | Drappeau §4.1.2: no spectral accumulation and finitely many imaginary parameters; Kim–Sarnak bound | define the subtype by the actual inequality `¬ 1/4 ≤ eigenvalue` and transfer finiteness, not a separately chosen finite list |
| P19–P20 | actual quotient representatives and L² membership | `Part3Gamma0QuotientConullTransport.lean`, `quotientL2ToReducedCarrier` | identify the source basis functions with `U z r` on the same quotient measure |
| P21 | zero constant term at every normalized cusp | cusp condition of the actual Maass basis; M.test characterizes K_z by zero rows a.e. | upgrade a.e. zero to pointwise zero for each smooth basis vector, in every original cusp frame |
| P22 | orthonormality | source basis orthonormal in Petersson/L² norm; M.section isometry | preserve the original hyperbolic measure exactly, including no factor 2 from the central kernel |
| P23 | completeness in K_z | external complete basis on the classical cusp L² space + M.test + M.section; M.smooth only if smooth-closure definition is chosen | prove the actual inclusion `K_z ≤ closure(span U)`; do not infer it from P21 |
| P24 | C² regularity in the normalized chart | smooth/real-analytic Maass eigenfunctions in the classical source | transfer through the exact normalized cusp map and scaling matrix |
| P25 | pointwise Laplace PDE in the normalized chart | actual eigenfunction equation of the classical basis | check sign, factor `y²`, eigenvalue and chart pullback agree exactly |

The existing `actual_cuspidal_hilbertBasis_of_complete_family` only consumes P20–P23;
it proves the HilbertBasis constructor from those hypotheses and does not
supply any of them. `actual_maass_basis_fourier_rows_of_quotient` consumes P20, P24, P25
(and derives quotient periodicity) to obtain nonzero Fourier K rows. The
zero row P21 is separate and is not supplied by the nonzero-row theorem.

## M.measure / M.section build-status correction

The historical files `Part3Gamma0CarrierAESection.lean`,
`Part3Gamma0CarrierMeasurableInverse.lean`, and
`Part3Gamma0QuotientConullTransport.lean` are explicitly labelled
SOURCE ONLY / UNCOMPILED / NOT_ROOT_ACCEPTED. They establish the reduced
carrier, conull measurable image, measurable inverse on that image and
one-way L² isometries at source level. They do **not** yet provide the final
global L² inverse from quotient to the image and zero-extension back to the
whole quotient. Consequently M.measure/M.section are not accepted suppliers
yet. See `M-SECTION-ACCEPTANCE-AUDIT.md` (commit
`d96f904e26c3d426cb860d582551156cf3c99e77`). Do not count these source
files as compiled M.section closure.

## Internal adapters already present

- actual_cuspidal_hilbertBasis_of_complete_family constructs a Lean
  HilbertBasis from explicit hU, hZero, hMaassOrth and hComplete. It does
  not prove hComplete. V4's M.complete must first prove the required
  inclusion using the same external classical basis and the M.test/M.smooth
  bridges; do not count the HilbertBasis constructor as that proof.
- actual_maass_basis_fourier_rows_of_quotient derives the Fourier K row
  from the same U and eigenvalue, using quotient periodicity, C2 regularity
  and the PDE.
- actual_normalized_cusp_frameFourier_eq_realK and
  realMaassKCoefficient_eq_value_at identify the actual K-mode coefficient
  from the height-one Fourier integral.
- The V4 candidates V4MaassLogTest, V4MaassZeroHeight, and
  V4MaassZeroModeEquivalence aim to prove that the existing all-frame
  zero-mode annihilator is equivalent to physical zero Fourier rows a.e.
  They remain uncompiled and unaccepted; they do not supply the external
  spectral family.

## What remains in scope

1. Compile and independently check M.test's physical zero-mode characterization.
2. Decide the exact classical L² cusp-space interface. If it is directly
   defined by zero constant terms at all cusps, M.test may identify K_z with
   it and bypass M.smooth. If it is defined as a smooth-cusp closure, prove
   M.smooth by right convolution/K averaging as registered in V4.
3. Prove M.complete: pull an arbitrary K_z vector through the actual
   measure-preserving section, approximate it by finite sums from the same
   complete classical basis, and push the same coefficients/error back by
   the complex-linear isometry. Do not infer this from U_j ∈ K_z.
4. Bind the source's actual Maass basis, level-z quotient realization and
   infinity/one cusp scaling to P13–P25, preserving source normalization.
5. Verify the finite exceptional subtype and eigenvalue-to-tau convention.
6. Match the height-one DI Fourier row to the existing Lean K coefficient
   with the manuscript's exact ABL-to-DI factor; retain positive spectral
   measure and all conjugation/sign conventions.
7. Keep Theorem J (EXT22) as the same-family, same-phase, same-interval
   explicit external input; only prove the partial-interval and scale adapters
   already registered in V4.

No new axiom, no proof of EXT18's theorem body, no altered arithmetic target,
and no F041/S07 closure claim is authorized by this map.
