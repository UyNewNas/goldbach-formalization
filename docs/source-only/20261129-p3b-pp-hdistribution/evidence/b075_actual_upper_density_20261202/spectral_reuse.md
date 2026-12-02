# B / Phase I: bounded audit of existing spectral and arithmetic suppliers

## Verdict and acceptance level

**No directly applicable proved supplier of the actual F041 common-frequency
spectral polynomial was located in this bounded audit.** The pinned dependency
does contain substantive source proofs of the pointwise complete Kloosterman
Weil bound and a short-variable Fouvry distribution theorem. Their actual types
do not by themselves supply the F041 medium spectral estimate.

Status: **SOURCE_REVIEWED / DEPENDENCY_UNVERIFIED_THIS_ROUND**. This child ran no
Lean compilation, axiom probe, or kernel replay and created no repository commit.
It does not promote a source `by` proof or an existing object file to a newly
verified supplier. New active Phase-I roots closed: 0. New frozen F roots closed:
0. New necessary finite-certificate coverage: 0.

## Versions and bounded search

- Active formalization branch: `codex/line-b-m001-actual-s1-20261201`.
- Formalization commit: `f63b9a65f0367cf8cd999dab720a8f8ba22c5611`.
- Actual GitHub recursive tree fetched from that immutable commit: 3,008 entries,
  `truncated=false`. A reusable copy is on P2 at
  `/workspace/line-b-f041-diagonal-invoice-20261202-47fb/b4_current_recursive_tree.json`.
- Installed Goldbach/MathlibNt dependency checkout:
  `/workspace/p31-isolated-dependencies-20261127/goldbach`, actual HEAD
  `09b97db5764ade1246bfb77206baa1b124760958`.
- Its manifest pins Mathlib
  `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.
- The four principal dependency sources read below were compared byte-for-byte
  against `git show HEAD:path`, and all matched the pinned checkout.

Three bounded directions were used:

1. Inventory the current formalization tree for spectral/Kuznetsov/Maass/Bessel/
   packet/cusp/exceptional/classical-input candidates, then input/distribution
   candidates. The spectral filename matches remain the previously reviewed
   `Part3ExceptionalWeightExtension`, `Part3ExceptionalWeightGeometry`, and
   `Part3SpectralReturn25`; the added audit source is not a new analytic supplier.
   This is a filename inventory, **not** a textual search of every formalization
   source or a complete declaration dependency graph.
2. Textually scan 803 Lean files in the pinned dependency directories:
   `MathlibNt/AnalyticNumberTheory` (745), `AnalyticNumberTheory` (44),
   `Goldbach` (7), and `MathlibNt/Analysis` (7). Case-insensitive searches for
   `Kuznetsov`, `Maass`, or `Maaß` found no matches. The relevant spectral-text
   matches concerned comments about zero-mode algebra or Perron/character-sum
   heights, not an actual automorphic spectral expansion. This evidence is
   scoped to these directories and search terms.
3. Read the exact candidate theorem types and their proof bodies, including
   the immediate complete-Weil prime input, actual short Fouvry distribution,
   and the current project's elementary long-slot alternative. No new external
   research, new library installation, or external theorem formalization was
   attempted.

Read-only P2 receipts: inventory `b82a865a2cee415b82300b6304414b5b`;
dependency scan `565ffe849413453ea892d85473c1b3ef`;
immutable tree `d032887580044cef97061d36a8797b89`;
exact candidates and pin comparison `cffe9fef0e1042158e293d8ba7020cc0`;
current input inventory `fa837c9a4d7c4157b0c63c7c3f33e60e`.
The initial broader name scan was narrowed before interpreting its noisy output.

## Candidate 1: actual complete Kloosterman Weil bound

Namespace:
`MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry`.

Source:
`MathlibNt/AnalyticNumberTheory/LargeSieve/LiLiuPrereqFouvryCompleteWeil.lean`.
SHA256:
`25088c4a18042c9da4d0673e048c2a2d14555b60bdc0c847de0d91b085b95baf`.

Exact public type:

```lean
theorem completeKloosterman_weil (q : ℕ) [NeZero q] (a d : ℤ) :
  ‖completeKloosterman q (a : ZMod q) d‖ ≤
    (q.divisors.card : ℝ) * Real.sqrt (q.gcd (a.natAbs.gcd d.natAbs)) *
      Real.sqrt q
```

The proof invokes the existing primitive-prime-power local-to-global theorem
with a locally proved primitive prime-power estimate. There is no Weil estimate
left as a hypothesis of this public declaration. The `_zmod` variant likewise
uses an arbitrary first residue and integer second frequency.

The same source gives:

```lean
theorem reciprocalInterval_fouvry {ε : ℝ} (hε : 0 < ε) :
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (_ : NeZero q) (d : ℤ) (X Y : ℝ),
    X ≤ Y → Y - X ≤ q →
    ‖reciprocalInterval q d X Y‖ ≤
      C * Real.sqrt (q.gcd d.natAbs) * (q : ℝ) ^ (1 / 2 + ε : ℝ)
```

Its proof supplies the actual complete Weil theorem to the previously proved
Fourier-completion implication. The immediate odd-prime supplier was also read:
`LiLiuPrereqFouvryHarcosPrimeWeil.lean`, SHA256
`6f65a9e8eff60744c0113d18ab1697614ce0ead0aa4a1773febe2b45ce741288`.
It explicitly derives the complete-sum bound from the existing root identities,
extension power-sum bound, and Cesaro argument. This audit did not independently
check the transitive proof objects of those imported results.

**Applicability boundary.** These are useful actual arithmetic sources. To use
them with the current kernel requires a precise dictionary between
`completeKloosterman` and `OriginalSmoothPoissonTail.kloosterman`, including
the frequencies `m*inverseResidue(c,z)` and `a*y`. A pointwise modulus estimate
does not already establish the common-level/common-frequency averaged bound
`ana:spectral-polynomial`. A triangle-inequality argument would need its own
proved comparison with the exact returned cost on the actual F041 range.
No such comparison was found or established here. Do not add a dictionary
lemma merely for a green result unless an actual needed cost bound consumes it.

## Candidate 2: actual short-variable signed distribution

Source:
`MathlibNt/AnalyticNumberTheory/LargeSieve/LiLiuPrereqFouvryDirectC2.lean`.
SHA256:
`b433dee6666993bc83f03e4e109a3e53650387097c26bc8cc541f47eade9e23f`.

The source proof of `direct_wellFactorable_signedError_c2` retains precisely:

- An actual family `T : ι → ℝ`, `N : ι → Finset ℕ`, `β : ι → ℕ → ℝ` and
  `BetaCoprimeSWFamily κ T N β`.
- Dyadic support `T(z) ≤ n ≤ 2*T(z)` and the fixed divisor-order beta bound.
- `4*M*T(z)=x`, `T(z)=x^ν`, and **`ε ≤ ν ≤ 1/10`** with ε positive.
- A real coefficient alpha on its original dyadic M interval and
  `SignedWellFactorable j (x^((5-5*ν)/9-ε)) c`.
- Actual residue `a ≠ 0` with **`|a| ≤ x`**, after the common eventual threshold.
- The full modulus interval `Ioc 0 floor(x^((5-5*ν)/9-ε))` and the original
  signed distribution error.

Its conclusion is `|signedError| ≤ x / (log x)^A`, for every natural precision A.
Its source proof uses `direct_total_prefix_cost_c2` and the actual signed-error
reduction, then spends a uniform power saving. It does not leave the concluding
energy bound as a free hypothesis.

`LiLiuFouvryPrimeC2.lean`, SHA256
`7b43b0c599ab1de7fe930e1f7c7d789e281f4fc929bcb4deddf20759fe60edaa`,
contains `primeC2_unconditional` and `primeC2_clean_unconditional`; their proof
bodies instantiate the same declaration with the actual prime-interval SW
family. This is a concrete supplier for a matching short family.

**Applicability boundary.** It does not automatically cover the current F041
medium family: the short-exponent restriction, modulus well-factorability,
real coefficient type, residue upper bound, and SW orientation all need exact
matching. In particular the frozen F041 range permits `|a| ≤ x^(1+kappa)` and
does not state `ν ≤ 1/10` for the entire family. The b=3/4 target change supplies
none of these missing implications. Only a proved reduction of the actual
Phase-I physical families to this theorem could remove the corresponding
medium work; that reduction was not found in this bounded audit.

## Existing project alternatives and input policy

`ImbalancedChen/Part3LongSlotDistribution.lean` at the current formalization
commit, blob `13288c1122f26135644bbd2c04f731f993ffa058`, was read through its
actual finite count proof and signed-error bound. It proves an elementary
long-integer-slot estimate such as

    norm(signedError) <= 2 * (short coefficient L1 mass) * (modulus L1 mass).

It explicitly retains the separate rough-slot/medium-distribution obligations.
It cannot be substituted for the actual F041 oscillatory estimate merely by
renaming its long integer interval.

`docs/EXTERNAL_REUSE.md`, current blob
`31aa71c696808b93f725e2bb5f0e753a4d8009a9`, records the need to verify literal
endpoint types, independent dependency closure and axiom probes before adopting
an external analytic result. Its historical .9 endpoint evidence is not evidence
for the current Phase-I .75 theorem. No new external assumptions were registered
or inserted by this child.

## Precise remaining obstruction

The exact actual-beta Poisson identity from parent commit f63b9a65 is available.
What remains absent from the reviewed supplier set is an actual construction and
estimate of its common signed m block that carries the manuscript's cusp/packet
conversion and the regular/exceptional spectral input, with the same interval
and phase at every level. The supplied scalar Eq24-to-Eq25 inequality does not
have that actual block on its left side. Generic `full_uniform` premises in the
exceptional extensions are not an instance of the missing actual estimate.

Terminal delta for this child: active phase b=3/4; proposed shared supplier is
the actual F041 spectral estimate; before and after the same hard analytic cut
remains; newly resolved information is the verified source inventory and the
precise applicability boundaries of two real arithmetic candidates. No new
proof helper, classical theorem formalization, or kernel acceptance is claimed.
Next indispensable action is to prove a manuscript-derived part of the actual
spectral estimate, or establish a valid reduction of the real Phase-I physical
family to an already proved narrower theorem. The latter must be supported by
the actual consumers and cannot be inferred from relaxed b or K alone.
