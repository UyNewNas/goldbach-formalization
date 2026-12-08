# C15 actual consumer review

Date: 2026-12-08 (Asia/Shanghai). Review baseline supplied by the parent: C14 commit `3ef1bcc85c9b992a0b1f55ec996582b036de7100`.

Scope: read-only inspection of existing local sources and accepted audit/checkpoint records. This review adds no Lean declaration, performs no compilation, makes no remote or Git request, and claims no new formal credit. The only file written by this review is this report.

## Decision

The smallest useful next module is an **actual W dyadic numeric adapter**: use the one mesh already returned by C14, preserve its original complete W family and external scalar bound, and instantiate the four strict numeric gates at the three lower lengths of the exact dyadic banks already used by C13. This can close one necessary adapter ancestor without constructing a full `MediumAtom`.

A generic monotonicity lemma alone is not this completion. `UniqueHalfOpenDyadicFactors.numeric_downward` already supplies that lemma. The new public result must attach it to the actual `betaEndpointFactors`, the actual banks `indices abc.1`, `indices abc.2.1`, `indices abc.2.2`, the original legal query, and the same preselected mesh. No new analytic hypothesis is needed for that result.

Constructing a record with arbitrary `alpha`, `beta`, or interval fields would not close the actual Medium application. The source-specific rough sequence, complementary sequence, discrepancy identity, uniform auxiliary SW estimate, and full signed Medium supplier remain distinct missing work.

## 1. Evidence and provenance

Reviewed local files:

| File | SHA-256 | Evidentiary role |
| --- | --- | --- |
| `work14/src/ImbalancedChen/P5OriginalWMeshNumericGates.lean` | `244a9bef2c3b0d52afc4e4171b55e97c9be89e08041f2351ea3eaa0cfa9cea25` | C14 accepted actual common-mesh supplier |
| `work13/src/ImbalancedChen/P5OriginalWPhysicalDyadic.lean` | `29a09c8282bdf251fbfc35ffdbf61689f01d47f1c87ca81fca91756011f89b19` | C13 accepted actual dyadic identity |
| `work13/supplier/src/ImbalancedChen/P5UniqueHalfOpenDyadicFactors.lean` | `d28a24f92b0704a85313805ac89ab2368b207d9a7fec42f38cd10a531f3b6312` | Accepted reusable dyadic API; its inherited source-only header does not override the later acceptance evidence |
| `work11/reuse-sources/Part3DistributionTargets.lean` | `a0b43f877bb7bcdf7606e19281521a0165538c08c0495a2a3e2d58b66aeb08cc` | Current source text for consumer review; no historical compile-source binding inferred |
| `work11/reuse-sources/Part3E1MediumPhysical.lean` | `195c3da246c2066b298dcfde6a2c537686cd1bc50510ec2016a38d25e97fcb72` | Current source text for the S2 consumer boundary; not a new accepted supplier |
| `recovery7/research_scope/coefficient-appendix.tex` | `267af54481f344e806d4cb3ad602aa7f32020b930845e2aa152b7daaa2f9a440` | Frozen manuscript application table: complete scale/residue, separate factors, external marked scalars, four size tests, separate error payment |

The C14 checkpoint is `stage14/docs/dev/mainline-c-f086-w-mesh-numeric/checkpoint.json`. It explicitly records: C13 reassembly not directly consumed, active dyadic gates not yet instantiated, no actual `MediumAtom`, no full `MediumAdmissible`, no `Fret`-to-discrepancy identity, no uniform SW/PP, no signed-error estimate, no logarithmic-chart error payment.

The same checkpoint and `evidence/binding-report.json` leave `Part3DistributionTargets` runtime-only. Its current source must not be retroactively attached to the old `.olean`. The C13 compiled audit `work13/downloaded/objects/round/logs/audit.log` independently prints the actual runtime definitions of `factorCarrier`, `MediumAtom.signedError`, and `MediumAdmissible`; the consumer formulas below agree with those printed definitions. This definition comparison supplies no missing historical source provenance. `Part3E1MediumPhysical` is used here to delimit its theorem type, not to extend the accepted object manifest.

## 2. The exact dyadic consumer

Write `D = UniqueHalfOpenDyadicFactors`. Its existing definitions are:

```lean
D.length k = ((2 ^ k : ℕ) : ℝ)
D.piece f k q = if 0 < q ∧ Nat.log2 q = k then f q else 0
D.indices Q = Finset.range (Nat.log2 (Nat.floor Q) + 1)
```

C13 `OriginalWPhysicalDyadic.actual_W_atom_dyadic_reassembly` uses

```lean
abc := OriginalWWholeAtomMediumGates.betaEndpointFactors
  N B eta bP (fun i => bR (labels i)) A ell
```

and the exact three banks `D.indices abc.1`, `D.indices abc.2.1`, `D.indices abc.2.2`. In the current original W family, instantiate `ell := nu * epsilon`. C14 has a different local variable also called `ell`, equal to the physical residual for the outer region; that variable is not the beta exponent.

The coefficients at indices `k1`, `k2`, `k3` are exactly

```lean
D.piece gamma1 k1
D.piece gamma2 k2
D.piece rho3 k3
```

where `gamma1`, `gamma2`, and `rho3` are the actual C13/C14 functions, including the original smooth factor, normalized convolutions, parity-selected small Rosser coefficient, and small-rough attachment. No replacement by arbitrary one-bounded functions is necessary.

The external scalar remains

```lean
((-1 : ℝ) ^ r /
  ((∏ i ∈ (List.ofFn labels).toFinset,
    ((List.ofFn labels).count i).factorial : ℕ) : ℝ)) *
  (actualPrimeLabelBlocksFactorial g1 : ℝ) *
  (actualPrimeLabelBlocksFactorial g2 : ℝ) *
  (actualPrimeLabelBlocksFactorial g3 : ℝ)
```

It must not be absorbed into an individual modulus coefficient while retaining an unsupported one-bound claim.

C13 already proves the exact finite identity with summand

```lean
scalar * D.piece gamma1 k1 a * D.piece gamma2 k2 b *
  D.piece rho3 k3 q * Fret (a * b * q)
```

on the three `Part3.factorCarrier (D.length ki)` carriers. `Fret q` is still

```lean
if Squarefree q then retainedRoughTest N cap w Z L H q else 0
```

and `H` remains arbitrary in that algebraic identity. Neither reconstruction nor coefficient support identifies this retained test with a concrete bilinear discrepancy.

## 3. Exact numeric obligation

The direct C15 consumer is the four-factor-length conjunct inside `Part3.MediumAdmissible`, specialized to the actual dyadic blocks. With

```lean
sigma := U1011OriginalFifteenMediumNumericGates.sigma n eta
A := U1011OriginalFifteenMediumNumericGates.innerQuery x U
  (U1011OriginalFifteenMediumNumericGates.zeta n eta)
q1 := D.length k1
q2 := D.length k2
q3 := D.length k3
```

the target is exactly:

```text
q1 < U * x^(-sigma)
U^2 * q2 * q3^2 < x^(1 - 8*sigma)
N^(7/32) * U * q1 * q2^5 * q3^2 < x^(2 - 15*sigma)
U^(23/16) * q1 * q2^(73/16) * q3^(39/16) < x^(2 - 15*sigma)
```

Here the natural target `N` is coerced to `ℝ`, and the displayed fractional exponents are real. The last line is exactly the `MediumAdmissible` expression after rational normalization of `1+2*(7/32)`, `5-2*(7/32)`, and `2+2*(7/32)`.

C14 already gives `1 ≤ abc.1`, `1 ≤ abc.2.1`, `1 ≤ abc.2.2` and these strict gates at `abc`. It does so for the original `x`, `U`, `kappa`, `kappa0` windows, all original ranks and outer cells, with one mesh chosen before `N` and the numeric threshold. Reuse that witness. The C14 lower `U` window gives `0 ≤ U` because a real power of positive `x` is positive.

The dyadic supplier already has:

```lean
D.length_one_le (k : ℕ) : 1 ≤ D.length k

D.numeric_downward
  (hU : 0 ≤ U) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
  (haA : a ≤ A) (hbB : b ≤ B) (hcC : c ≤ C)
  (hg : NumericGates N x U A B C s) :
  NumericGates N x U a b c s
```

The smallest missing library-level bridge is `1 ≤ Q → k ∈ D.indices Q → D.length k ≤ Q`; its proof can use the existing `Nat.log2`/floor semantics, and the separate dyadic-reuse review owns that proof detail. Once this bound is instantiated three times, `numeric_downward` supplies every gate without redoing a monomial argument. The target covers every bank member, including zero coefficient blocks, and needs no active-block or nonzero witness hypothesis. C14's `1 ≤ Q` excludes the problematic `Q < 1` bank case.

Do not replace the lower lengths by `2 * D.length ki`. `factorCarrier Q` is a closed enclosing carrier `[ceil Q, floor (2Q)]`; the actual `piece` is half open and vanishes at its upper boundary. The numeric gates consume the lower length `Q`. This preserves the trivial factor `q=1`, preserves uniqueness at powers of two, and spends no new reserve.

## 4. Fields already reusable and fields still missing

The following is a prospective field mapping, not a claim that the actual `MediumAtom` has been constructed.

| Medium field or condition | Exact intended value / condition | Current supplier or remaining obligation |
| --- | --- | --- |
| `d.U` | Original medium variable `U` | C14's original medium window; it is not the inner query `A` |
| `d.V`, `d.scale` | `V = x / U`, with exact `U*V = x` | Positive `U` makes the scalar identity elementary; the actual source convolution still has to be exhibited |
| `d.residue` | `(N : ℤ)` | Gives `d.residue.natAbs = N`; no fixed-residue replacement |
| Moving-residue bounds | `C⁻¹*x ≤ N ≤ x^(1+kappa)` | Already C14; use `c0 = C⁻¹` with its positivity |
| `d.Q1`, `d.Q2`, `d.Q3` | `D.length k1`, `D.length k2`, `D.length k3` | `length_one_le`; proposed actual dyadic numeric application |
| `d.gamma1`, `d.gamma2`, `d.gamma3` | Complex casts of the three actual dyadic pieces above | Exact coefficient definition, no scalar absorption |
| Modulus coefficient norms | `‖d.gamma_i q‖ ≤ 1` | C14 actual unit bounds + `D.piece_unit`; complex real-cast norm is `abs` |
| Modulus coefficient coprimality | `d.gamma_i q ≠ 0 → q.Coprime N` | C12 `actual_W_atom_coefficient_coprime_target` + `D.piece_coprime`; the real/complex nonzero conversion is algebraic |
| Modulus carrier support | Piece nonzero implies membership in the corresponding `factorCarrier` | Already `D.piece_support`; C11 actual support supplies C13 reconstruction |
| `d.intervalLo`, `d.intervalHi`, `d.alpha` | One actual rough interval and one actual coefficient function, fixed before the modulus sum | Not supplied by C11–C14; arbitrary caller fields would not identify the actual source |
| Alpha unit and roughness | Norm at most one; every prime divisor of nonzero alpha exceeds `x^(1/(log(log x))^3)` | Actual source proof still required; the modulus-side rough `rho3` support is a different condition |
| `d.beta` | Actual complementary sequence, with one fixed divisor exponent `B` | Actual source factorization and divisor bound still required |
| `1 ≤ V`, large complete scale | `1 ≤ V`, `exp(exp 1) < x` | Eventual scalar thresholds/window consequences can be integrated later; C14 currently states `1 < x`, not this full admissibility package |
| `UniformAuxiliarySW` | The same alpha/interval family, with constants uniform before the atom, auxiliary factor and modulus | Missing analytic supplier, separate from `MediumAdmissible` |
| `MediumAtom.signedError` identification | Exact primitive-coprime discrepancy on the actual alpha/beta carriers | Missing actual `Fret`/physical discrepancy assembly, with original squarefree/retained tests accounted for |
| Full signed Medium estimate | One final norm of the signed three-factor sum, uniform over the actual family | `RestrictedMediumTarget` and `RestrictedMediumObligation` are definitions of the obligation, not proofs |

Existing exact APIs for the coefficient transfer are:

```lean
D.piece_unit (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ 1) (k n : ℕ) :
  |D.piece f k n| ≤ 1

D.piece_coprime (f : ℕ → ℝ) (N : ℕ)
  (hc : ∀ n, f n ≠ 0 → Nat.Coprime n N) (k n : ℕ)
  (h : D.piece f k n ≠ 0) : Nat.Coprime n N
```

These hypotheses are supplied by actual C14/C12 coefficients. There is no reason to add them as new unexplained assumptions of an alleged actual application.

## 5. Analytic boundary

The actual `MediumAtom.signedError` is the three separate factor-carrier sum of

```text
gamma1(q1) * gamma2(q2) * gamma3(q3) * discrepancy(q1*q2*q3).
```

`discrepancy(q)` is a double sum over the fixed alpha and beta carriers of `alpha(n)*beta(m)` times the residue indicator minus the primitive-coprime mean `1_{(nm,q)=1}/phi(q)`. It is not an unrestricted mass mean, and its alpha interval and coefficient functions cannot depend on the summation modulus. C13's arbitrary retained `H` must be linked to these actual fields by proof, including the treatment of squarefree collisions and the retained rough operation. Simply choosing a new `H` to make the formula true does not establish the source application's identity.

`UniformAuxiliarySW F C0` has the quantifier order

```text
for every A>0, there are C>0 and x0>1,
then for every family member i and every k,q,b,
the same auxiliary-coprimality error has the prescribed log saving.
```

An estimate with a separate constant for each atom does not supply it. C15 must not introduce SW or full Medium as free hypotheses and then record those suppliers as closed.

`Part3E1MediumPhysical.exists_physicalS2_medium_gevreyWindow` first assumes full `MediumAdmissible B sigma kappa c0 d`. It additionally requires a split length `D`, families `R`, `H`, `Rs`, and `lambdaTrim` with geometric, common-cutoff, divisor, and coprimality conditions. Its conclusion is

```text
‖sum physicalSameCutoffS2FixedD - sum physicalSameCutoffS2ZeroFixedD‖ / d.V
  ≤ C * (d.U^2 / (D*d.Q1)) * d.scale^(-sigma/2).
```

This is the physical S2 contribution with its exact zero mode removed. It does not assert the whole `MediumAtom.signedError` estimate, does not prove the missing uniform SW field, and does not by itself complete prime-product insertion or the F086 density supplier.

The frozen manuscript application table also retains logarithmic charts and stronger local logarithmic accuracy, marked external scalars, prime-power terms, squarefree collisions, and exact product `N` terms. The dyadic block-bank cardinality formula is a finite algebraic identity; it does not pay these analytic summation errors.

## 6. Recommended one-module acceptance boundary

Suggested module purpose: `P5OriginalWDyadicNumericGates` (name advisory only).

1. Import the accepted C14 common-mesh result and accepted dyadic API. Reuse C13's exact bank/coefficients; retain or explicitly reference its existing reassembly identity without reproving it.
2. Prove only the required lower-length bound from bank membership if no accepted theorem already states it. Use the dyadic-reuse agent's result rather than a second duplicate proof.
3. Return the same C14 mesh and original complete W family/scalar-norm conclusion. Add the actual all-bank dyadic strict gates under the same original numeric thresholds and parameter windows. No extra analytic assumptions, changed coefficients, narrower ranks, new cutoff reserves, or alternate mesh selection.
4. If the public bundle includes dyadic unit/coprime fields, fill them directly from C14/C12 and the existing piece lemmas; this is optional integration, not new analytic scope. It is unnecessary to define a new record solely to hold these facts.
5. Acceptance credit is at most one new verified necessary adapter ancestor after the parent's normal strict compilation/audit/kernel/provenance gates. Formula roots, F086, `h1011`, full Medium, SW, prime-product insertion, density, and finite coverage receive no closure increment from this module.

This route is smaller than constructing all of `MediumAdmissible`, and its result is a concrete missing input to that future actual construction. Its success must be described as actual dyadic gate application on the existing mesh, with the analytic suppliers still open.
