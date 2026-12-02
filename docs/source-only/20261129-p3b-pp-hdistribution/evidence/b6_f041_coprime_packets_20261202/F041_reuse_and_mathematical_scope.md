# B6: unique smooth/coprime divisor for the actual F041 packet mass

## Admission and cost decision

Classification: **ESSENTIAL_MATH**, with immediate actual consumer
`f041ActualBeta`'s coprime packet squared-mass partition. It discharges the
arithmetic fact that each positive `|q.1|` belongs to exactly one smooth
divisor packet. It does not assert Eq. (24), replace the actual beta weight,
or close the spectral-return formula F041.

The source is the frozen manuscript's paragraph before
`ana:packet-coefficient`, as translated and checked in the B5 paper derivation
`actual_amplitude_and_packet_derivation.md`, equation (18). The actual residue
remains `A = a.residue.natAbs`. The actual consumer excludes `q.1 = 0`, so
`u = q.1.natAbs` is nonzero. Signs are preserved in the beta coefficient;
the factorization is performed only on its absolute first index.

Reuse comparison under version 0.1.6:

1. Reusing an accepted complete multi-prime packet partition would be cheapest;
   the bounded current-project and pinned Mathlib search located none.
2. The old `ordCompl` is a single-prime complement and would require another
   multi-prime induction and interface. The project threshold `smoothPart`
   is defined by a real cutoff, not by exactly the primes dividing `A`.
3. Completing the original finite divisor argument needs one declaration and
   no new canonical factorization function, valuation framework, coefficient
   family, or weaker S1 budget. This is the chosen route.
4. F049 and the generic accepted densityConstant chain are unchanged and need
   no new specialization or replay for this arithmetic deduction.

## Exact declaration

Module: `ImbalancedChen.P3BM001ActualSquareE2W4SmoothCoprime`.
Namespace: `ImbalancedChen.Part3.M001`.

```lean
theorem f041_existsUnique_smooth_coprime_divisor
    (A u : ℕ) (hA : A ≠ 0) (hu : u ≠ 0) :
    ∃! ν, ν ∣ u ∧ ν.primeFactors ⊆ A.primeFactors ∧
      Nat.Coprime (u / ν) A
```

`ν != 0` is a consequence of `ν | u` and `u != 0`, not another assumption.
The existing `Nat.exists_dvd_pow_iff` identifies the prime support condition
with the manuscript notation `ν | A^∞`, using the already available nonzero
hypotheses. No new wrapper is needed for this equivalence.

## Proof

The qualifying divisors of `u` form a nonempty finite set: `1` qualifies.
Choose its largest element `ν`. If `u/ν` shared a prime `p` with `A`, then
`ν*p` would divide `u` and have all prime factors in `A`, while `ν*p > ν`.
This contradicts maximality and proves `Coprime (u/ν) A`.

For uniqueness, a qualifying divisor `ν` divides `A^ν` by the existing
`Nat.dvd_pow_self_iff`. If `μ` also qualifies, then `u/μ` is coprime to
`A^ν`, hence to `ν`. From `ν | μ*(u/μ)` obtain `ν | μ`. Interchanging
`ν` and `μ` gives equality. This argument does not assume the coprime
partition that it is meant to prove.

## Immutable reuse sources

All fetched from `leanprover-community/mathlib4` at
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`:

| Source | Git blob | Reused declarations |
|---|---|---|
| `Mathlib/Data/Nat/Factorization/Basic.lean` | `754d9c2792659f68a624086c9ce9af3ce90e0737` | `Nat.dvd_pow_self_iff`; `Nat.exists_dvd_pow_iff` for manuscript interpretation |
| `Mathlib/Data/Nat/PrimeFin.lean` | `91f5c33b25f84f1acea3150f9202d845a65876c1` | `Nat.Prime.mem_primeFactors`; `Nat.prime_of_mem_primeFactors`; `Nat.dvd_of_mem_primeFactors` |
| `Mathlib/Data/Nat/Prime/Basic.lean` | `e059d0ae408fdf5dcf90e34afbcc397a2f880a9b` | `Nat.Prime.not_coprime_iff_dvd`; prime divisor of product and prime divisibility |
| `Mathlib/Data/Nat/GCD/Basic.lean` | `67090bcc09ac64376fe015eff09fc221ee258eaf` | `Nat.Coprime.of_dvd_left`; `Nat.Coprime.dvd_mul_right` |
| `Mathlib/NumberTheory/Divisors.lean` | `442b660cf4ab74a220c688e91e59762eb82ad68a` | `Nat.mem_divisors`; `Nat.pos_of_mem_divisors`; `Nat.one_mem_divisors` |
| `Mathlib/Data/Finset/Max.lean` | `9b281484b8f465846713498a0e86b69e8dd0e8b4` | `Finset.max'_mem`; `Finset.le_max'` |

The first five sources are locally saved in `b6_factor/pinned/`; the parent
also saved the pinned source inventory, including `Finset/Max`, in `b6_mathlib/`.
These reads and this proof description alone are not compilation evidence.
The parent owns the real pinned compile, exact-source binding, axiom report,
and independent kernel replay before any acceptance.

## First compiler evidence and mathematical review

Status: **COMPILED**, not yet dependency-audited or independently kernel-replayed
at the time of this child review. The parent reported the exact target compiled
with no diagnostics in P2 job `a7e1b2b7b4634268900d7688d22fc8d0` (2.076 seconds).
The compiled source SHA256 is
`5a8e319effbb62accb69d9272a1998999ddf5946d57c152109d249fc7568a14a`;
the object SHA256 is
`d24712c7a2819c77276b5641e2312e6ac466788846d84e027bc7f8e59de1dd20`.
The local source digest was independently recomputed after that report.

Boundary and direction checks:

- If `u = 1`, its sole positive divisor is `ν = 1`; the quotient is `1`,
  which is coprime to every `A`. The nonempty witness and maximality proof
  still apply, with no implicit `u > 1` assumption.
- If `A = 1`, its prime support is empty, so any qualifying positive `ν`
  is `1`; the quotient is `u`, which is coprime to `1`. The proof of
  uniqueness uses `ν | 1^ν` and reaches the same conclusion. There is no
  implicit prime factor of `A` assumption.
- The finite set is nonempty because `1 ∈ u.divisors` follows from
  `u != 0`, and `1.primeFactors` is empty. The maximal member is positive
  by `Nat.pos_of_mem_divisors`; this is exactly the positivity needed for
  `ν < ν*p` when the common factor `p` is prime.
- A hypothetical common prime divides the **quotient** `u/ν`; the proof
  uses `u = ν*(u/ν)` to show `ν*p | u`. It does not incorrectly multiply
  a divisor of `ν` again without available multiplicity.
- Both factors' prime supports are retained when passing to `ν*p`.
  A prime divisor of the product divides either `ν` or `p`; the latter
  case gives equality with `p`. This remains valid for repeated prime
  factors and arbitrary powers.
- The uniqueness goal is `μ = ν`. Its first divisibility goal is
  `μ | ν`, obtained from `Coprime μ (u/ν)` and `μ | u`; the second is
  `ν | μ`, using the symmetric hypotheses. Thus the two applications of
  `Nat.Coprime.dvd_mul_right` match the actual division direction.
- No sign choice is made in this arithmetic theorem. The actual consumer
  supplies absolute first coordinates and retains the original signed
  beta coefficient, so the arithmetic partition does not identify positive
  and negative coefficients or cancel them.

This review found no missing arithmetic premise or mismatch in the existence
or uniqueness direction. Full F041 remains open at the analytic cut below.

## Remaining cut

Even after the arithmetic theorem and its actual finite beta consumer pass,
F041 still needs actual amplitude separation with quantitative bounds, the
registered spectral input instantiated at the actual cusp/scale/sign data,
and the complete regular/exceptional estimate. The new packet partition
must not be counted as an additional frozen F formula closure.
