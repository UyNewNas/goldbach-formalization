# Actual retained E1 and its Cauchy payment

## Source and exact target

This continuation starts at `dd4997c9a49d46c10e556459379b81a7be558df1` on
`codex/line-b-m001-actual-s1-20261201`. The frozen 2026-11-06 analytic appendix
defines the finite retained first exponential sum in `ana:E1-definition`
(lines 199–207) and bounds it in `ana:E1-final` (lines 368–373). The source
is preserved in
`evidence/exact_product_payment_20261201/frozen/analytic-appendix.tex`,
Git blob `7cf3bbb16cd8924565eb439e474e0674f04631da`.

For `x = a.scale = a.U * a.V`, `D = 2^j`, and `R = 2^k`, the target is

\[
\|\operatorname{actualDyadicRetainedCrossE1}(a,j,k)\|
\le C\,\frac{U^2}{DQ_1}\,x^{-\sigma/2}.
\]

The actual definition uses the integer frequency window
`floor(10 * log(x)^5 * (D * Q1 * R / V))`, both frequency signs, the original
primitive modulus filter, signed moving residue, original alpha carrier,
and `actualDispersionLambda`. Its Fourier factor is the transform of the
same `GevreyCutoff.cutoffSchwartz` used in the physical modulus weight.
The normalization divides the physical retained sum by `V` exactly once.

## Proof and reused suppliers

`P3BM001ActualCrossNonzero.lean` adds
`ImbalancedChen.Part3.M001.exists_actualDyadicRetainedCrossE1_power_saving`.
The constant and scale threshold precede `B`, `kappa`, the admissible atom,
and both dyadic indices. The only separate scalar premises are
`0 < sigma` and `0 < c0`; the original `MediumAdmissible` gates are retained.

The proof directly applies the existing
`ImbalancedChen.Part3.exists_retainedS2_medium_gevreyWindow` with `Ccut = 10`.
It uses the existing private `cross_active_sum` to identify the original
half-open sum with the generic closed-carrier sum after filtering zero
Lambda coefficients. This equality preserves nonzero summands and signs.
Occupied blocks obtain their small-divisor condition from
`actualBlock_scale_bounds`. The actual physical factor bound,
`cross_actualLambda_sharp`, and `mediumAdmissible_literalLambda_coprime`
provide the remaining arithmetic premises. Unoccupied blocks are exactly
zero and do not require a false small-divisor assumption for arbitrary `j`.

This specializes the finite retained theorem itself. The separate estimate
of the complete nonzero series and its truncation-tail theorem are not
needed for this proof.

## Consumption in the original Cauchy estimate

`P3BM001AuxiliarySWConsumer.lean` adds
`ImbalancedChen.Part3.M001.exists_fixedCutoff_cauchy_E2_of_uniformAuxiliarySW`.
It retains the original family, admissibility, and
`UniformAuxiliarySW F C0` hypotheses. It consumes the existing
`exists_fixedCutoff_cauchy_E1E2_of_uniformAuxiliarySW`, then pays its actual
finite E1 term using the new bound.

Writing `Y = Q1 * 2^j` and `T = U / log(x)^sep`, the conclusion is

\[
\begin{aligned}
\|\mathcal S_{j,k}-E^{\rm exact}_{j,k}\|^2
&\le 4VY\bigl(1+\log(2V)\bigr)^{2^{2B}-1}\\
&\quad\times\left(
 V\Re E_2(a,j,k,T)+C\frac{VU^2}{Y(\log x)^A}
\right).
\end{aligned}
\]

The existing private `square_payment_log_le_power` with exponent
`sigma/2` supplies the common logarithmic threshold. In particular,

\[
-2V\Re E_1\le2V\|E_1\|
\le 2C_E\frac{VU^2}{Y(\log x)^A}.
\]

The new constant is `CA + 2 * CE`. The separation exponent and the signed
actual E2 are unchanged. No assumption about the sign of E1 or E2 is added.
No increase in the requested bracket accuracy `A` is necessary at this step.

## Verification

**PASS**, completed on 2026-12-02 at 09:01:55 Asia/Shanghai. Final P1 task:
`job_b24317e07a5a497e9afd55d2774d56a3`, exit code `0`.

| Gate | Observed result |
| --- | --- |
| Project source closure | All 114 reachable `ImbalancedChen` modules compiled from the recorded source manifest. |
| Strict target compilation | Both modified modules passed `lean -j2 -M16000 -DwarningAsError=true`. |
| Source screen | The 114 current source hashes match the submitted configuration; the comment-stripped screen found no `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`. |
| Transitive axiom audit | Both new declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The verifier rejects any additional axiom. |
| Independent kernel replay | `leanchecker --verbose` passed for each of the two target modules in the recorded import environment. |
| Lake environment source check | Both targets passed with `lake env env LEAN_PATH=<recorded isolated overlay and package path> lean -j2 -M16000 -DwarningAsError=true`. |
| Final object snapshot | The registered main objects and their available private/server companions were hashed after acceptance: 1,076 path/hash entries. |

The toolchain is Lean `v4.33.0-rc1`, executable commit
`62eed1db4d67327ec8120be05f1a1b0847d74561`. The manifest pins Mathlib to
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1` and goldbach to
`09b97db5764ade1246bfb77206baa1b124760958`.

The full 114-module project compilation occurred in task
`job_11436d78368d4e6eb8cf9ed8588a4a69`; that attempt subsequently stopped
because the default Lake search path selected the incomplete shared
goldbach cache. The final task reused those compiled project objects
after checking source hashes, object hashes, direct-import object
fingerprints, and the recorded environment. It reran both declaration
audits, both kernel replays, and both Lake source checks with the explicit
isolated import overlay. The final attempt therefore has zero freshly
compiled project modules and 114 verified reuse entries. This is not a
`lake build` claim.

The verifier registered 215 goldbach-source objects and compiled 48 of
them from the pinned Git source in the isolated workspace to restore
missing dependencies. The remaining external objects were reused caches
with recorded fingerprints. The shared goldbach checkout had unrelated
untracked files and a broken Git alternates path; the verifier used an
owned pinned Git object store and did not write to the shared checkout.
This evidence does not claim a complete rebuild or independent replay of
Mathlib or all external dependencies. Independent replay covers the two
target modules; axiom auditing covers the two new declarations and their
transitive proof dependencies.

Exact accepted source SHA-256 values:

| Module | SHA-256 |
| --- | --- |
| `P3BM001ActualCrossNonzero` | `8dbf3184c01b7c0f3530266324c20433e5837a931372fed69d667ee3c60b2cd2` |
| `P3BM001AuxiliarySWConsumer` | `386f434d06855fc14c06f6647d3d7985931690658df08fa59f44ce3317b4d629` |

Evidence is stored in `evidence/actual_retained_e1_20261202/`:

- `verification-summary.json` and `axioms.log` give the accepted outcome.
- `source-manifest-and-screen.json` records all 114 project source identities.
- `verification-bundle.tar.gz` contains the exact input configuration,
  verifier, receipt, dependency/object snapshots, commands, compiler logs,
  and replay logs. SHA-256:
  `07e7fe25a5a22be7af571928b6a52867a9f6db0e4c10a48d74e38e34c81fc322`.
- `task-history.json` and `compiler-task-history.tar.gz` retain all seven
  verification submissions, their lossless stdout/stderr, and the five
  submitted script/configuration versions. Resource reservation refusals
  and environment failures remain visible separately from proof checks.

The final verifier SHA-256 is
`5856a390cd2c5fcfd2085ec1b0d4884c7ca5e94558489d03f297f10e20715695`.

## Closure boundary and next exact obligation

The accepted local closure is `ana:E1-final` for the actual finite dyadic
sum, followed by its use in the original Cauchy consumer. This checkpoint
adds **one manuscript subformula closure and one downstream consumer**.
The consumer
remains relative to the original auxiliary SW and admissibility premises.
Complete locked formulas newly closed: **0**. Full M-001, F041, and the
unconditional `hUpper` remain open.

The exact-product correction remains on the Cauchy left-hand side. Its
global norm sum is already paid by `actualExactProductCorrections_log_saving`,
and the original signed error is linked by
`signedError_sub_tail_sub_deleted_sum_norm_le` and
`signedError_eq_smoothTail_add_deleted_blocks`. The global smooth-tail
supplier `exists_actualSmoothTailSignedError_log_saving` is also available.
These are later assembly suppliers, not consequences of this checkpoint.

The remaining nonzero analytic term in this Cauchy bound is the actual E2.
`actualSquareRetainedCRT_eq_V_mul_actualSquareE2` fixes its physical
normalization. The three-cell native expansion and
`exists_actualSquareRetainedCRT_norm_le_barePrefixMax` reduce it to the
original weighted bare-prefix maxima, with the proved variation loss
`x^(5*kappa + eps)`. A uniform spectral estimate for those actual maxima,
preserving the original Lambda pair and clean gates, is still required.
The scalar spectral-cost comparisons alone do not supply that estimate.

The next finite obligation is the exact `q`-to-signed-spacing reindexing
inside the same anchored bare-prefix. With
`f = (n1 - n2) / (q*d)`, the recovered `q_f` must remain in the original
prefix interval, and `(q_f*d)*f = n1 - n2` and the original `cleanGate`
must stay visible. `P3BM001SignedSpacing` already provides the arithmetic
division, nonzero recovery, magnitude, and inverse-cancellation facts.
Their consumption in the actual finite prefix is still open. After that
step, the original Lambda expansions, cross-coprime partition, and
positive-square Cauchy chain must supply the genuine spectral input.
`Part3SpectralReturn25` can consume a spectral-cost bound once obtained;
it does not establish a bound for `actualSquareE3BarePrefixMax`.

The genuine HB auxiliary SW theorem and the existing physical row-4
licence can supply their respective local interfaces. The row-4 licence
does not establish admissibility of every physical HB/W row.
