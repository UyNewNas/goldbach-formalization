# F041: regular height summation and positive-measure exhaustion

Baseline: `1dbe5709dd36f0835c745430eb7e602d01efca0d`. Branch: `codex/line-b-m001-actual-s1-20261201`.

Archive source: `082e55b2b0a82c422b3b9391f41ec21d1f2cbad9`, paths
`docs/source-only/20261102-resume-30j/spectral_regular/Part3RegularCumulativeShellPayment.lean`
and
`docs/source-only/20261102-resume-30k/regular_continuous/Part3RegularPositiveMeasureExhaustion.lean`.
Only scalar prerequisites consumed by the full positive-measure summation
and the full positive-measure proof are extracted. The obsolete PacketData
tail and its separate finite-cut proof are not imported. Source corresponds
to the regular spectral summation paragraph of ana:spectral-polynomial.
External cumulative quadratic-form estimates and Bessel bounds remain
explicit primitive inputs; measurability and local L2 membership are retained.
The full positive-measure L1 bound and genuine cutoff convergence are conclusions.
No external large sieve or automorphic spectral identification is proved here.

Roots:
- `ImbalancedChen.Part3.RegularPositiveMeasureExhaustion20261102.regular_R1_integrable`
- `ImbalancedChen.Part3.RegularPositiveMeasureExhaustion20261102.regular_integral_exhaustion`

Strict compile: task `0b81e5feb2024700b0866b104005718d`, exit 0,
12.05176348600071 s, peak RSS 3254910976 bytes.
Command:
```sh
lean -j1 -DwarningAsError=true -o lib/ImbalancedChen/Part3RegularPositiveMeasureExhaustion.olean ImbalancedChen/Part3RegularPositiveMeasureExhaustion.lean
```
Named root axiom audit and independent
`leanchecker --verbose ImbalancedChen.Part3RegularPositiveMeasureExhaustion`:
task `560f04fba549480798aff5efeb23ad24`, exit 0, 6.8938951610034565 s,
peak RSS 3148140544 bytes. Both roots depend only on propext, Classical.choice,
Quot.sound. Lean 4.33.0-rc1; Mathlib e4c91783ca8e6a7c693ae624ade32fd22d4e43c1.
Source SHA256 `93be312ba94d1e550cb8368e949ec6b8034f654d01b58a5883a4d8992b897f5a`.
Object SHA256 `05cbe48cf401c2d7600553504e97e3f98dd7192d86118fc0ac1467e512101a19`.
Source git blob `3fd9c30c90c14251a5967b646931baf4d1c4e260`.
First two compilation attempts failed on archived API/strict lint issues;
the corrected source passed without weakening the two roots. The module
imports only pinned Mathlib modules; no existing repository declaration is changed.
No complete F041 or (24), F043, hUpper, or terminal DAG closure is claimed.
Next actual consumer: the physical regular direct-sum measure and the
original n/m functionals at each z, nu, with the classical bounds applied
at their stated hypotheses; the regular and exceptional contributions
must then be returned to the actual common signed Poisson block.
