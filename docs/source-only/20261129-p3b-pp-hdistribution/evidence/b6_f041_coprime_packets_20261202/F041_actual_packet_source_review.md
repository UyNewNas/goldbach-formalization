# B6 actual F041 packet mass: source and acceptance boundary

## Fixed source and current consumer

The manuscript is `UyNewNas/chen-imbalanced-semiprimes` at
`b09e5791235ea2249ebc100db9d728251b276efa`,
`paper/release-20261106/en/analytic-appendix.tex`, blob
`7cf3bbb16cd8924565eb439e474e0674f04631da`.
The relevant source is `ana:beta-definition`, the definition of `B²` and
`Bν²` immediately before Poisson summation, `ana:packet-coefficient`, and
the exceptional term of `ana:spectral-polynomial`.

The actual existing coefficient is
`ImbalancedChen.Part3.M001.f041ActualBeta a k S i y p₁ t H p`.
Its carrier is `f041BetaImage a k S i y H p`, a finite image of the original
label tuples. Its key has type `ℤ × ℕ`; the first coordinate is the signed
determinant variable, not its absolute value. The already accepted
`f041W4SmoothBlock_eq_diagonal_add_poissonOffDiagonal` retains the zero
determinant separately and sums this exact coefficient over the nonzero
image. No arbitrary replacement coefficient is needed for this step.

## Minimal arithmetic target

Let `T` be any finite subset of the actual nonzero beta image. This allows
the original sign, dyadic `y,z`, and level-coprimality restrictions to be
retained verbatim when the later spectral consumer supplies them. It also
allows the entire existing nonzero image as the immediate instance. No
change to the original coefficient occurs when choosing `T`.

Set `A = a.residue.natAbs`, and use precisely

```
V = (T.biUnion (fun q => q.1.natAbs.divisors)).filter
      (fun ν => ν.primeFactors ⊆ A.primeFactors)
Tν = T.filter (fun q => ν ∣ q.1.natAbs ∧
                         Nat.Coprime (q.1.natAbs / ν) A)
```

The target is the exact double-sum identity

```
∑ ν ∈ V, ∑ q ∈ Tν, ‖f041ActualBeta ... q‖²
  = ∑ q ∈ T, ‖f041ActualBeta ... q‖².
```

Each nonzero signed key is counted exactly once by the unique decomposition
of its positive absolute value. Positive and negative keys with the same
absolute value remain distinct elements of `T`; their contributions are
never identified or merged. Repeated underlying original labels remain
inside the existing complex beta sum, before its norm is squared. This
does not replace `|sum weights|²` by a sum of squared label weights.

The arithmetic supplier must prove genuine existence and uniqueness of
`ν | |q.1|`, prime support of `ν` contained in that of `A`, and
`Coprime (|q.1| / ν) A`. A finite partition by a chosen arbitrary function
would not identify the manuscript packet and is not sufficient.
`a.residue ≠ 0` is retained to identify the prime-support condition with
the source notation `ν | A^∞`. The case `A = 1` is included. Every index
in `V` is positive because it divides a nonzero key; no zero packet is
created. An empty actual carrier gives empty sums directly.

## Reuse and proof shape

The current actual-beta source itself already uses
`Finset.sum_fiberwise_of_maps_to` when forming beta from the original
labels. The later accepted `CoprimeRecentering` uses
`Finset.sum_eq_single_of_mem` and `Finset.sum_comm` to prove an exact
arithmetic partition. Reuse those same finite-sum APIs here. After
interchanging the two finite sums, existence supplies the unique index,
membership in `V` follows from the current key's divisor set, and
uniqueness kills every other summand. No generic mass framework or new
estimate is needed.

## Literal transformed-coefficient bridge

For a fixed positive packet index, the signed map
`q ↦ (q.1 / (ν : ℤ), q.2)` is injective on `Tν`. Its inverse on the image
is `(n,z) ↦ ((ν : ℤ) * n,z)` because the natural divisibility condition
implies integer divisibility. This justifies rewriting the same fibre sum
as a sum over the literal packet argument `(ν*n,z)`. The coprime mask in
`Tν` is necessary: without it, the key with `A=2`, `|q.1|=2` belongs both
to `ν=1` and `ν=2`, so the sum of unrestricted `Bν²` is not `B²`.

After the classical source conversion, the coefficient is additionally
multiplied by the two exact unit phases displayed in B5 equation (13).
Their norm is one. Establishing a phase norm alone does not establish the
Kuznetsov or packet identity that produced those phases. In particular,
the negative Hecke-index convention remains an external-input
application condition. The finite arithmetic result can be accepted
without claiming that analytic identity.

The candidate module now defines `f041CoprimePacketQuotientCarrier` as the
literal image under integer division and
`f041ActualCoprimePacketBeta` as the original beta evaluated at the inverse
key, with membership of that inverse key in `T`, the quotient coprime mask,
and both literal phases. This membership mask zero-extends the actual
restricted source coefficient globally; carrier-external values of the
unrestricted original beta cannot silently enter a later spectral norm.
Since quotient
keys retain the sign of the original key, the positive spectral variable
in those phases is `q.1.natAbs`. Thus the Fourier phase is
`k₂ * ν * |n| / (4Y) + k₃ * z / (4Z)` and the packet phase is `-|n|/z`.
On the negative dyadic branch, this is precisely the convention in B5:
the original beta argument remains negative and its sign is absorbed into
the effective residue `a′`; the positive spectral index remains `|n|`.

This avoids implicitly inventing a negative Hecke-index convention.
It does not claim the source conversion at that negative effective residue
has been accepted. The negative-index external application gate remains
unchanged. On the positive branch `|n|=n`, so the displayed packet phase
is the source's literal `e(-n/z)`.

The quotient mask equality uses the existing exact
`Int.natAbs_ediv_of_dvd`, after `Int.natCast_dvd` converts the original
divisibility condition. Reconstruction uses `Int.mul_ediv_cancel'`.
The two phase norms use existing `Complex.norm_exp_ofReal_mul_I`.
`Finset.sum_image` applies only after reconstructing the original key,
which proves injectivity even before an estimate is taken.

`f041ActualCoprimePacketBeta_mass_eq_fibre` therefore proves the literal
coefficient mass equals the original coprime fibre mass.
For every positive packet index,
`f041ActualCoprimePacketBeta_eq_zero_of_not_mem` additionally proves the
globally defined coefficient vanishes off that finite quotient carrier.
Its proof uses the original membership mask and the inverse key
`((ν : ℤ) * n,z)` to construct actual fibre membership; integer and natural
exact division identify that image with the proposed quotient key.
`f041ActualCoprimePacketBeta_total_mass` composes that identity with the
unique arithmetic partition. A true signed/dyadic application supplies
`T := f041SignedDyadicBetaCarrier a k S i y H p Y Z negative` and uses
the compiled `f041SignedDyadicBetaCarrier_subset` as its support proof.
No new copied theorem is necessary for that instance.

## Status before compilation

This review records source reasoning; it does not itself certify a build.
The arithmetic factorization and actual double-sum consumer must pass the pinned Lean compiler, axiom
audit, source/object binding, and independent replay before being counted
as accepted necessary ancestors. F041 remains OPEN until the actual
spectral bound and every required analytic application are proved.
No F049, F048, mass-limit, or K-density supplier needs to be changed or
replayed for this arithmetic target. New frozen-formula closure count
for this target alone is **0**; there are **0** new numerical certificate
identifiers.
