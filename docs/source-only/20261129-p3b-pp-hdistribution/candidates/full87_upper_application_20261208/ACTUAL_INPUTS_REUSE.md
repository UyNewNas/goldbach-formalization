# Original Full87 A inputs available to the existing B upper consumer

Date: 2026-12-08 (Asia/Shanghai). This is a pinned source/receipt review only.
No Lean task, new public lemma, certificate computation, Git write, or fresh
consumer acceptance was performed in this subtask.

A pin: `f81c00e9b5d2ae48b67c81802724eae1afbd554b`.
B pin: `11dc833d50abdf7b967ba0cadfcc86f7a823d093`.
Exact source blobs and the original receipts are in `SOURCE_BINDINGS.json`.

## 1. Original selector and its exact order

The reusable theorem is
`P1Full87OriginalFourthTaggedDensity.exists_original_fourth_tagged_source_gain`
from A overlay `P1Full87OriginalFourthTaggedDensity.lean`, blob
`4cad34f94d7f12d8637cbbc24fd3c353cd6061b7`.

Its quantifier order is exactly:

```text
nu eta betaMax > 0
→ exists r0; forall r >= r0
→ exists n0; forall n >= n0
→ exists e0 > 0; forall e : Rational, 0 < e < e0
→ forall chi, 0 < chi < e/10
→ exists q0 > 0; forall q >= q0
→ forall omega_src <= 1/100
→ let d := sourceData originalRows4 originalAdmission4 e q chi omega_src
→ exists fallback_m >= 2
→ exists beta, 0 < beta < 1/8, beta < betaMax,
     nu*beta < 1/1000, nu*beta < sigma fallback_m/128
→ exists tau0 > 0
→ exists N0 >= 2
→ forall N >= N0, Even N
→ forall tau, 0 < tau <= tau0
→ same actual-family conclusions below.
```

The source `omega_src` has an upper bound only in this statement; it must not
be confused with the positive roughness exponent called `ω` in the B consumer.
The fallback `m` is not the historical mesh. The exact `sourceData` constructor
has `d.e = e` and `d.m = refinedMesh q` by reduction.

For each requested B precision `delta > 0`, selector choices may depend on
that precision, but all choices from `r` through `tau` must be fixed before
`N` grows. The theorem is stronger in its fine width: `N0` is chosen before
all `0 < tau <= tau0`. No new stronger uniformity in delta, e, or the later
outer smooth width may be inferred.

## 2. Literal family equality

Set

```text
w(N) = N^(nu*beta^2)
z(N) = N^(19/96)
L(N) = N^(nu*beta)
Q(N) = P4AUpperTaggedBetaAttachment.support N N w(N) z(N)
Rho(N) = P1Full87ActualTaggedCoefficient.rho
  (P4AOriginalFull87HistoryCore.width r) n d fallback_m
  N N w(N) z(N) tau L(N).
```

`P1Full87ActualTaggedCoefficient.rho` is literally a definition applying
`P4AUpperTaggedBetaAttachment.rho` to the exact
`P1Full87ActualCompilerReads.keep/tag (width r) n d fallback_m N`.
Its source blob is `ed6350980c94db51ba8adcc80e14593c688887f0`.
There is no comparison, replacement policy, or second coefficient.

For every selected even `N >= N0` and `0 < tau <= tau0`, the selector returns:

- `1 < w`, `1 < L`, `w <= z`, `w <= L`, `z <= N`;
- the normalized density bound in section 5;
- `forall k : Integer, actualSmallRoughIndicator N z k <= physicalDivisorSum Q Rho k.natAbs`;
- `forall b, abs (Rho b) <= 1`;
- `forall b, Rho b != 0 -> Squarefree b and b.Coprime N and b < N^(599/1000)`.

## 3. Exact mapping to the existing B consumer

The consumer is
`P3BWallPaidTerminal.eventually_RealB_le_densityConstant_log_of_tagged_high_conductor_above`
in B `P3BTaggedHighConductorUpperTerminal.lean`, blob
`ef0ad20eba2f4692f6fb284e31c8e33adbd9b17a`.

| B argument | Actual A choice at precision delta |
|---|---|
| `ω delta` | `nu * (beta delta)^2` |
| `ell delta` | `nu * beta delta` |
| `tau delta` | one fixed positive width at most its selected `tau0 delta` |
| `e delta` | `(d delta).e` cast to real |
| `m delta` | `(d delta).m = refinedMesh (q delta)` |
| `keep delta N` | `CompilerReads.keep (width (r delta)) (n delta) (d delta) (fallback_m delta) N` |
| `tag delta N` | the corresponding literal `CompilerReads.tag` |

The B hypothesis `hω` follows from `nu > 0` and `beta > 0`.
Because `0 < beta < 1/8 < 1`, `beta^2 < beta`; hence
`0 < nu*beta^2 < nu*beta < 1/1000 < 19/96`.
This supplies `hωmax`, `hEll`, and `hell` with the original constants.
`ht` is the chosen positive tau. `he` follows from the selector's positive
rational `e` and the literal `sourceData.e` projection.

The two already-verified B prefix suppliers use this same family. Their
historical parameter must therefore be `(d delta).m`, never `fallback_m delta`.

## 4. hMajor and hCap require only existing finite conversions

### hMajor

The already-proved declaration
`ImbalancedChen.actualSmallRoughIndicator_eq_sieveProduct_natAbs`
has the unconditional type

```lean
(N : ℕ) (z : ℝ) (k : ℤ) :
  actualSmallRoughIndicator N z k =
    if Nat.Coprime k.natAbs (sieveProduct N (Nat.ceil z)) then (1 : ℝ) else 0
```

It is in `ImbalancedChen/RealPhysicalUpperWeightBridge.lean`, blob
`f622e42ee16f58494b09783583f0c1148e3f7a3d`, identical at the inspected A and B pins.
It covers zero and negative integers, so no new positivity or target condition
is needed for this conversion. Use the selector majorant at `(n : ℤ)`:

```lean
have h := hmajorant (n : ℤ)
rw [actualSmallRoughIndicator_eq_sieveProduct_natAbs] at h
simpa only [Int.natAbs_natCast, P1Full87ActualTaggedCoefficient.rho] using h
```

This is a reuse recipe, not a fresh compiled snippet in this subtask.
The exact natural ceiling remains `Nat.ceil z`; no floor/strictness change occurs.
The outer eventual form is obtained with `eventually_ge_atTop N0` and the
original `Even N` implication.

### hCap

The selector already bounds every nonzero coefficient, without requiring
membership in Q. For the B consumer, ignore its extra `q ∈ Q` hypothesis and use

```lean
have hNreal : (1 : ℝ) <= N := by exact_mod_cast (show 1 <= N by omega)
have hexp : (N : ℝ)^(599/1000 : ℝ) <= (N : ℝ)^(3/5 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le hNreal (by norm_num)
exact ((hsupport q hnonzero).2.2).le.trans hexp
```

The `N >= 2` side condition already follows from the selector's threshold.
This neither changes the active carrier nor assumes every element of Q
has nonzero coefficient. No new public cap lemma is needed.

## 5. Density is still a matching numerical obligation

Write

```text
rawBudget(N) = raw (parent6 d fallback_m N false) N N 0 z(N)
                 * log(N) / singularSeries N
               - sum c : Cell, cellIntegral c.
```

The accepted selector proves

```text
physicalDensitySum Q(N) Rho(N) * log(N) / singularSeries N
  < rawBudget(N) + eta.
```

It does not prove `rawBudget <= densityConstant`, and its actual normalized
gain must not be relabelled as a numerical density endpoint.
For example, using `eta = delta/2` still requires a valid matching eventual
bound `rawBudget(N) <= densityConstant + delta/2` at those same selected
parameters before hDensity follows. Choosing a separate parameter witness
for that numerical bound does not suffice.

Once that exact missing bound exists, the already-proved
`ImbalancedChen.density_le_manuscriptScale_iff_normalized`
with `N >= 2` converts the normalized result to the B hDensity scale:

```lean
density <= coefficient * (singularSeries N / Real.log (N : ℝ)) ↔
  density * Real.log (N : ℝ) / singularSeries N <= coefficient
```

It is in B `ImbalancedChen/ActualUpperDensityAssembly.lean`, blob
`e363dee459e99b2be6f83f2c70b15f8968fd4817`. No new scaling wrapper or
reproof of log/series positivity is required.

## 6. Historical acceptance, not new replay

The original-selector receipt at A is
`verification/p1a-line-a-20261130/evidence/P1Full87OriginalFourthTaggedDensity/VALIDATION_RESULTS.json`,
blob `8e470c33018dea91e41703d3b066084dd476511b`.
It records P1 task `job_52aefacee633427da14170e7e9d6220a`, succeeded/exit 0,
Lean 4.33.0-rc1, Mathlib `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`,
202.125 seconds and peak aggregate RSS 10,207,617,024 bytes for the combined task.
Both source modules have compile, independent leanchecker, and named axiom
audit exit 0. The selector source SHA256 is
`4bdca0fd772ef1692f02a2d823f0287729e543860cffdfac036e722aaa3bd927`;
this subtask freshly checked that the current source bytes match that receipt.
The receipt reports only `propext`, `Classical.choice`, `Quot.sound`.

The supporting actual tagged density receipt is blob
`e0fa4beb7e5b020960b46f1199bb1125e4424e1e`; its target has normal compile
8.169 seconds, independent kernel replay 8.269 seconds, and olean SHA256
`e5cf88344f417c8858db1ecfaaa0966ea4b02177e30f9aa419d05593551977f8`.
These are reusable historical results. They do not establish present remote
object availability, A/B binary compatibility, or a new full B consumer check.

## Scope decision

Reuse the original selector and the existing indicator, rpow, and density
conversion suppliers. The indispensable remaining application work is the
common precision-indexed selection, exact actual Above hypothesis, matching
numerical density endpoint, original ClassicalInputs applicability, and a
valid joint source/object context. No new A numeric coverage, no fresh F/S1
closure, and no external analytic theorem-body proof arises from this review.
