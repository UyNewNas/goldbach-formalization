# F041 actual spectral supplier audit

## Lock and scope

- Audit date: 2026-12-02 (Asia/Shanghai).
- Formalization repository: `UyNewNas/goldbach-formalization`.
- Branch: `codex/line-b-m001-actual-s1-20261201`.
- Locked head: `ce41e7e9851e421fa41462e9483e19a39d2abdcf`.
- Frozen manuscript: `UyNewNas/chen-imbalanced-semiprimes`, commit
  `b09e5791235ea2249ebc100db9d728251b276efa`,
  `paper/release-20261106/en/analytic-appendix.tex`, blob
  `7cf3bbb16cd8924565eb439e474e0674f04631da`, labels
  `ana:W4-expansion`, `ana:beta-definition`, `ana:off-diagonal-kernel`,
  `ana:spectral-polynomial`, and the returned polynomial immediately following it.
- Source review used the locked recursive GitHub tree (not truncated), a filename
  inventory for spectral/returned/Kuznetsov/cusp/packet/Bessel/exceptional/level-average/
  Poisson candidates, and direct source inspection of the modules below.
- This is a bounded audit of the actual chain and the identified candidate modules;
  it is not a claim that every archived file or every theorem in the whole repository
  has been searched textually. Default-branch code-search negatives were not used as
  evidence about this locked non-default branch.

## Source-reviewed existing modules

All paths in this section refer to the locked head. These existing modules were
source-reviewed; they are **not** counted as newly proved or independently replayed
in this round.

| Module | What it supplies | What remains explicit or absent |
| --- | --- | --- |
| `ImbalancedChen/Part3SpectralReturn25.lean` | Exact scalar Eq24-to-Eq25 comparison, including occupied common cutoff and theta = 7/32 | No bound for an actual Kloosterman sum, actual spectral expansion, or actual spectral norm. Its own documentation says the comparison presupposes a separate analytic proof. |
| `ImbalancedChen/Part3ExceptionalWeightExtension.lean` | Finite-vector common-interval completion, exceptional weight continuation, convergence from uniformly bounded finite spectral truncations | `full_uniform` for the same coefficient array and the spectral/eigenvalue input remain hypotheses. |
| `ImbalancedChen/Part3ExceptionalWeightGeometry.lean` | The actual Y0 geometry, threshold ratios, packet power cancellation, and interval/level plateau transport | Explicit `hlambda : 975/4096 ≤ lambda i` and `full_uniform`; no actual Maass coefficient family or verified classical input instance is constructed. |
| `ImbalancedChen/Part3CommonIntervalFourier.lean` | Common interval Fourier completion and logarithmic coefficient loss for an arbitrary vector | No actual Kuznetsov or regular/exceptional spectral estimate. |
| `ImbalancedChen/Part3PhysicalSmoothReciprocalPoisson.lean` | Exact physical Poisson identity with the unit mask, inverse(z), positive linear-frequency sign, absolute convergence, and the full signed integer frequency series | No Kuznetsov or returned spectral inequality. |
| `ImbalancedChen/Part3ActualReciprocalSquarePoissonCore.lean` | An earlier exact physical reciprocal-square Poisson source | Does not directly instantiate the current `f041ActualBeta` grouped kernel. |
| `ImbalancedChen/Part3CommonSmoothCutoff.lean` | The fixed bump, smoothness, plateau, compact support, and Fourier normalization | Its convenient support bound `[1/2,3]` is weaker than the actual bump's `[1/2,5/2]` support; the new instance proves the tighter bound needed by the current carrier. |
| `docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BM001ActualSquareE2W4Beta.lean` | The actual signed beta, its exact grouped kernel, and the exact zero/nonzero determinant split | No analytic estimate of that kernel. |
| `docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BM001ActualSquareE2W4Expansion.lean` | The original actual square expansion and reciprocal phase identity | No spectral estimate. |
| `docs/source-only/20261129-p3b-pp-hdistribution/ImbalancedChen/P3BM001ActualSquareE2W4Smooth.lean` | Actual W4 majorization by one common smooth profile and actual occupied blocks | The profile may be chosen as `CommonSmoothCutoff.dyadicCutoff` using its existing nonnegativity and plateau theorems. |
| `ImbalancedChen/Part3E3FixedDTransport.lean` | The exact private `reciprocalAt` and its dictionary with `reciprocalPhase` | Its unit mask must be preserved in the new physical kernel instance. |

## Frozen formula and parameter dictionary

With both signs treated on their original blocks, put

\[
 B^2=\sum_{y,z}|\beta(y,z)|^2,\qquad
 B_\nu^2=\sum_{y,z}|\beta(\nu y,z)|^2.
\]

The manuscript's nonzero-frequency spectral polynomial is

\[
 |\mathcal L_P|^2\ll x^\epsilon P_0
 \left\{\sum_{\nu\mid a^\infty}(|a|\nu)^\theta
 (Y/\nu+Z+T_0)(P+Z+T_0)B_\nu^2
 +(C^2Z)^\theta(Y+Z)^{1-\theta}(P+Z)^{1-2\theta}B^2\right\},
\]

where

\[
 P_0=\frac{PC^4Z}{|a|PY+C^2Z},\qquad
 T_0=\frac{|a|PY}{C^2},\qquad \theta=\frac7{32}.
\]

The precise existing Lean consumer is
`ImbalancedChen.Part3.SpectralReturn25.eq24_to_eq25_seven_thirtyseconds`,
with its occupied cutoff version
`eq24_to_eq25_on_occupied_commonPoissonBlock`.

| Lean argument | Manuscript meaning |
| --- | --- |
| `A` | `abs(a)` |
| `U` | `Y`, the determinant-frequency size; it is not the original convolution slot named U |
| `C`, `D`, `Z` | Original kernel scales C, D, Z |
| `V` | `P`, the common Poisson frequency block size |
| `S : Finset ℕ` | The actual positive packet divisor index set, not an arbitrary replacement for all `nu | a^infinity` |
| `B : ℕ → ℝ` | The norms `B_nu`; `eq24Cost` and `eq25Cost` use `(B nu)^2` |
| `Ball : ℝ` | The total norm `B`; both costs use `Ball^2` |

Thus the current actual beta **squared norm** insertion must be linked to
`(B nu)^2`, not supplied as the value of `B nu` and squared again. A legitimate
future consumer can use square roots together with exact nonnegative square-root
identities, or prove an explicit squared-mass dictionary. The norm input and the
actual spectral estimate are different premises.

The scalar consumer proves

\[
 (D/C)^2\,\mathrm{eq24Cost}+D^2YZB^2
 \le x^{2\eta}\,\mathrm{eq25Cost}
\]

on the actual occupied common cutoff. This inequality does not contain the actual
kernel on its left side. Consequently it cannot supply the missing kernel estimate.

## This round's concrete source instance

New module: `P3BM001ActualSquareE2W4BetaPoisson.lean`.

1. `f041BetaKernel_eq_poisson` identifies the current actual kernel, at the fixed
   `CommonSmoothCutoff.dyadicCutoff`, with

   \[
   \sum_c 1_{(z,c)=1}\psi(c/C)
   \sum_{m\in\mathbb Z}\frac Dc\widehat\psi(mD/c)
        S(m\bar z,ay;c).
   \]

   The finite c carrier is exactly the original `smoothMajorantCarrier`. The b
   carrier is justified by the actual bump's support `[D/2,5D/2]`; it is not silently
   extended to the looser `[D/2,3D]` convenience support. The c=0 case is excluded by
   the already proved positivity of an occupied majorant carrier. Nonunit z terms
   vanish by the original reciprocal unit mask, rather than by an added assumption.

2. `f041W4SmoothBlock_eq_diagonal_add_poissonOffDiagonal` substitutes that identity
   into the original actual-beta nonzero determinant sum. The diagonal is retained
   separately. It does not take absolute values of individual beta summands, drop
   signed determinants, truncate m, or remove the zero Poisson mode.

The physical supplier is
`OriginalSmoothPoissonTail.Physical.finiteKernel_poisson`; its source establishes
absolute convergence through `completed_summable_norm`, and the kernel equality
uses the original signed integer series, not a nonsummable-tsum convention.

Profile admission is already supplied by the existing actual W4 majorization:
`f041W4Image_le_smoothBlocks` and `f041W3FixedBlock_le_smoothW4` accept a single
profile with nonnegativity and plateau. The exact inputs for this instance are
`dyadicCutoff_nonneg` and
`fun x hx1 hx2 => (dyadicCutoff_eq_one ⟨hx1,hx2⟩).ge`.
The name `exists_fixedCutoff_cauchy_E2_of_uniformAuxiliarySW` alone is not used to
assert profile identity: that earlier consumer has a cutoff in its actual E2
definition, while this step chooses the admissible common W4 majorant explicitly.

## Minimal remaining hard cut

Within the reviewed actual chain, no supplier was found proving the spectral
polynomial for the **actual** common-m Kloosterman block above. The next hard
analytic obligation is to build the actual normalized block `L_P`, with the
manuscript's actual test function and actual beta, and prove its norm-squared
bound by `eq24Cost`. It must retain the exact cusp/packet transformation and
the common m functional. No new free `hSpectral` or arbitrary-array
`full_uniform` wrapper was introduced in this round.

The applicability checks that remain at that cut are substantive:

- The Kloosterman-to-cusp/Kuznetsov representation must use
  `S(m*inverse(z), a*y; c)` and the original `(c,z)=1` gate. The normalized amplitude
  must retain its `C/c` contribution; replacing the actual `D/c` factor by `D/C`
  requires the manuscript's normalization, not just the scalar return lemma.
- The regular direct-sum norm must be the actual Maass, holomorphic, and continuous
  families with the manuscript's measures/normalizations and Bessel shell weights.
  The generic vector completion theorem does not construct those families.
- The exceptional `full_uniform` premise must be verified for those same actual
  coefficients. The level-averaged common interval must be independent of z and
  spectral height. Choosing a separate endpoint or phase for each level invalidates
  the common-functional application.
- The external packet/cusp input must match
  `beta_nu(n,z)=1_(n,a)=1 beta(nu*n,z)e(-n/z)`, its
  `(|a|*nu)^(theta/2)` cost, and its unchanged common m functional. A theorem for
  unrestricted or independently truncated coefficients does not discharge this.
- The actual finite packet index and coefficient support must be identified.
  Positivity of nu alone is sufficient for scalar algebra, but is not a replacement
  for packet divisibility/support admissibility.
- Both signs of y and m must be transported through their correct spectral signs.
  The m=0 term must be estimated and entered once, at `D^2*Y*Z*B^2`; it must not be
  counted as a nonzero spectral block or omitted when applying Eq24-to-Eq25.
- The common truncation `P ≤ x^eta*C/D`, Fourier tails, dyadic summation loss,
  packet loss, and each epsilon allowance must fit the calibrated global saving.
  The occupied-block scalar theorem pays `x^(2*eta)`; eta cannot be silently treated
  as the full final epsilon. The locked F041 residue range is
  `c0*x ≤ |a| ≤ x^(1+kappa)`; this original range and the positivity/nondegeneracy
  of all physical scales must be supplied by the actual calibrated F041 parameters.
  Any additional range required by a selected classical supplier must be checked
  individually against those parameters. No unspecified delta restriction is added
  to the frozen manuscript's hypotheses.

The actual norm insertion completed by the parent can then discharge the coefficient
mass input of the returned polynomial. It cannot itself discharge the preceding
Kloosterman-to-spectral norm inequality.

## Progress accounting

- New actual source instantiation: the exact beta kernel Poisson identity and its
  actual W4 off-diagonal consumer.
- New regular/exceptional spectral estimate proved here: **0**.
- F041 / UniformRestrictedMedium root closures from this subtask: **0**.
- F043 and `hUpper` are not closed or modified by this subtask.
- Existing scalar and interval suppliers remain classified as source-reviewed
  prior work; they are not recounted as new progress.
- No repository commit was created by this child agent, and no other agent's
  source file was modified.

Final compiler, axiom-audit, replay, and content-hash evidence is recorded separately
in `actual_beta_poisson_verification.json` and `actual_beta_poisson_audit.log`.
