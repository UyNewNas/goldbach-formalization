# Independent mathematical review: actual F041 packet mass

## Reviewed source and verdict

Reviewed candidate:
`b6_packet/P3BM001ActualSquareE2W4PacketMass.lean`.

SHA256 recomputed during this review:
`e14c89e6ce1e06fc4d9c9c6742ee15b4058536b1567851dc6c15d310fe221dc9`.

The review also read the existing definition of `f041ActualBeta` in
`P3BM001ActualSquareE2W4Beta.lean`, the frozen manuscript's
`ana:kernel`, `ana:packet-coefficient`, `ana:spectral-polynomial`, and
the packet phase paragraph in `app:classical`, and the B5 actual-amplitude
derivation, equations (13)--(16). The frozen manuscript identity is
`UyNewNas/chen-imbalanced-semiprimes@b09e5791235ea2249ebc100db9d728251b276efa`,
`paper/release-20261106/en/analytic-appendix.tex`, blob
`7cf3bbb16cd8924565eb439e474e0674f04631da`.

**Verdict:** the candidate faithfully proves the finite arithmetic and norm
identity for the actual beta coefficient, including the literal carrier's
zero extension, and preserves the coprime condition needed for disjoint
packets. No mismatch with equation (13) of the B5 derivation was found.
This is an arithmetic input to F041. It does not prove that a spectral
coefficient equals this packet function, and F041 remains **OPEN**.

This is a read-only source and mathematical review. The parent owns the
candidate's final compilation, axioms, dependency graphs, exact object
binding, and independent kernel replay. The review adds no Lean theorem,
compiler job, or Git write.

## 1. The actual coefficient and label multiplicities

The existing beta is a complex sum over all original labels mapping to a
signed key `(y,z)`:

```lean
f041ActualBeta ... q =
  ∑ v ∈ (f041BetaLabels ...).filter (fun v => f041BetaKey H v = q),
    f041BetaWeight ... v
```

Every mass in the candidate is the squared norm of that whole complex
coefficient. It never unfolds the label sum into a sum of squared label
norms. Hence interference among labels, cancellations, repeated labels'
contributions, and the signed coefficient are retained. The quotient map
is proved injective on the **key fibre**; it does not deduplicate underlying
labels or change the original aggregation.

## 2. Literal signed/dyadic carrier and the mask

`f041SignedDyadicBetaCarrier` filters the unchanged actual beta image by:

- the nonzero first key and its chosen sign;
- `Y ≤ |y| < 2Y` and `Z ≤ z < 2Z`;
- `Nat.Coprime a.residue.natAbs z`.

This is the original support restriction in the actual signed dyadic block.
The `negative` Boolean chooses one sign before packetization. The public
subset theorem directly supplies the `hT` required by the total-mass
theorem. The literal application is simply

```lean
f041ActualCoprimePacketBeta_total_mass
  a k S i y p₁ t H p
  (f041SignedDyadicBetaCarrier a k S i y H p Y Z negative)
  Y Z k₂ k₃ ha
  (f041SignedDyadicBetaCarrier_subset a k S i y H p Y Z negative)
```

No new specialization declaration or auxiliary coefficient bound is needed.
The arithmetic theorem permits arbitrary real `Y,Z`: its use of the phases
requires only their unit modulus. For a nonempty literal dyadic carrier,
the displayed nonnegative-coordinate inequalities already force positive
`Y,Z`; positivity required by later analytic inputs is not asserted here.

The packet function's condition

```lean
((ν : ℤ) * q.1, q.2) ∈ T ∧
  Nat.Coprime q.1.natAbs a.residue.natAbs
```

is essential. It zero-extends the **selected** actual carrier, including
its sign, dyadic intervals, and level coprimality. Without the membership
mask, the function could pick up unrelated actual beta keys outside that
block. The reviewed definition includes the mask, and the norm proof
establishes that it is true at each quotient key before simplifying it.

## 3. Signed quotient labels and positive phases

For an original nonzero key `y = εu`, `u > 0`, and a positive divisor
`ν | u`, integer division gives the signed quotient `εn`, where `n=u/ν`.
The quotient carrier retains that sign as a label. Reconstruction multiplies
this signed quotient by `ν`, so the beta argument is exactly `(ε νn,z)`.

The two phases use the **absolute** quotient coordinate and are therefore

\[
e\bigl(k_2\nu n/(4Y)+k_3z/(4Z)\bigr)e(-n/z).
\]

This agrees with equation (13), after the original sign has been absorbed
into the effective residue and `b_ε(u,z)` denotes the selected signed beta.
It avoids the incorrect `e(+n/z)` that would result from inserting a negative
quotient directly into the last phase. The original fixed Fourier index `t`
inside `f041ActualBeta` is retained; `k₂,k₃` are the separate new amplitude
Fourier indices.

This definition does not give a value to a negative Hecke index and does not
prove the negative-residue classical packet identity. The correspondence
between this ordinary coefficient and the registered spectral input remains
an external-application obligation, including the sign/parity convention.

## 4. Reindexing and disjointness

The quotient map sends each fibre key `(y,z)` to `(y/ν,z)`. Exact divisibility
gives multiplication reconstruction. Applying reconstruction to two equal
quotient keys proves injectivity on the fibre. The use of `sum_image` is
therefore justified; no colliding original keys are discarded.

`Int.natAbs_ediv_of_dvd` is applied only after proving exact divisibility.
Consequently the quotient coprimality mask is the original arithmetic
condition `Coprime (|y|/ν) A`, not an assertion about rounded division.

The finite packet indices include only divisors of some actual absolute
first coordinate whose prime factors lie in `A.primeFactors`. For each
key, the arithmetic supplier proves existence of exactly one such divisor
with a coprime quotient. The double-sum proof uses that uniqueness to kill
all other indicator terms. It does not assume unrestricted smooth-divisor
fibres are disjoint. In particular, it avoids the invalid identity that
would count a coefficient at `A=2,u=2` in both `ν=1` and `ν=2` packets.

The mass-equality proof removes the two explicit phases by the existing
unit-norm formula for complex exponentials of a real multiple of `I`.
Thus it proves equality of the literal coefficient masses, not an inequality
against an arbitrary replacement norm.

## 5. Boundary cases and the support lemma

- **Empty `T`:** its divisor union and every fibre are empty. Both sides
  of the total-mass identity are zero; the proof contains no nonemptiness
  assumption on `T`.
- **`A=1`:** the smooth divisor of each positive first coordinate is `1`.
  Its quotient is automatically coprime to `1`; all actual mass is in that
  one packet. The arithmetic supplier and the finite-sum proof cover this
  case without requiring a prime factor of `A`.
- **Zero first coordinates:** the total-mass theorem explicitly excludes
  them via `hT`. This is the previously separated off-diagonal carrier,
  so no diagonal mass is silently allocated to the packet sum.
- **`ν=0`:** it does not occur in `f041CoprimePacketIndices`, because
  natural-number divisor finsets contain only positive divisors. The
  finite fibre-mass equality is valid even for arbitrary `ν=0` and `T`,
  since divisibility forces a fibre's first coordinate to be zero and
  its quotient reconstruction is still exact.
- **Global zero extension:** unlike that finite equality, the claim that
  the packet function vanishes outside its quotient carrier needs
  `ν>0`. If `ν=0` and `T` contained a zero key, the mask could otherwise
  be true at many signed quotient labels. The reviewed final support
  theorem has the explicit hypothesis `hν : 0 < ν` and uses it for
  multiplication/division cancellation. This is the correct boundary.

For a positive packet index, the support proof reverses the quotient map:
a hypothetical nonzero branch at `q` gives the original key `(ν*q.1,q.2)`
in `T`; its absolute first coordinate is divisible by `ν`, its quotient
is coprime by the branch condition, and division returns `q`. Thus `q`
belongs to the stated finite quotient carrier, contradicting the premise.

## 6. Acceptance scope and remaining cut

The new result provides exact finite squared-mass accounting for the actual
coefficient after its explicit unit phases. It is available to the exceptional
term only once the actual spectral input has been applied to that coefficient.

The following are not supplied by this module: the actual smooth amplitude
Fourier separation and summable derivative bounds; the correct cusp/scale
conversion; the signed classical packet identity; the regular and exceptional
spectral estimates with all physical parameters; or the full quantitative
`ana:spectral-polynomial` bound. No hypothesis posing those conclusions is
inserted into this module.

| Task | Status |
|---|---|
| Exact actual carrier, phase, multiplicity and finite arithmetic review | PASS for source SHA256 `e14c89e6ce1e06fc4d9c9c6742ee15b4058536b1567851dc6c15d310fe221dc9` |
| Final compile, dependency audit and independent kernel replay | Parent reports PASS for the same final source SHA256 in job `f95c8746365a466995988c2a48514355`: six axiom reports restricted to `propext`, `Classical.choice`, `Quot.sound`; independent replay of both new modules; graph with 57 project declarations. This child independently checked the source digest and the support lemma's `hν > 0`, but did not rerun those acceptance gates. |
| New frozen F formula closures from the packet arithmetic | **0** |
| F041 actual spectral formula | **OPEN** |
