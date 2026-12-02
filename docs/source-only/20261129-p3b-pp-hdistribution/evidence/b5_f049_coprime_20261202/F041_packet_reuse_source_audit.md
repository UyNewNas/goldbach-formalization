# B5: pinned source candidates for the actual packet partition

## Scope

These declarations were read directly through the GitHub file connector from
`leanprover-community/mathlib4` at the existing dependency pin
`e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`. The check is source-only: no
`#check`, local Lean compile, transitive axiom report, or independent kernel
replay was performed. It supplies specific reuse candidates for equation
(18) of `actual_amplitude_and_packet_derivation.md`, not a new generic
packet framework.

No actual smooth/coprime factorization theorem was located in these bounded
file reads. The largest qualifying divisor argument in the main report
uses the following existing arithmetic primitives.

## Exact declarations and immutable sources

### Smooth support notation

Source:
[Mathlib/Data/Nat/Factorization/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/e4c91783ca8e6a7c693ae624ade32fd22d4e43c1/Mathlib/Data/Nat/Factorization/Basic.lean).
Blob `754d9c2792659f68a624086c9ce9af3ce90e0737`.

```lean
theorem Nat.dvd_pow_self_iff {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) :
    n ∣ k ^ n ↔ n.primeFactors ⊆ k.primeFactors

theorem Nat.exists_dvd_pow_iff {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) :
    (∃ m, n ∣ k ^ m) ↔ n.primeFactors ⊆ k.primeFactors
```

These exactly identify the finite index's prime-factor support with the
manuscript notation `nu | A^infinity`; both nonzero hypotheses are genuine.
`nu != 0` comes from divisibility of the actual nonzero first beta key,
and `A != 0` comes from `a.residue != 0`.

The same file contains the single-prime complement theorem
`Nat.coprime_ordCompl`, but applying it to one prime does not by itself
supply the full set of primes dividing `A`. No multi-prime decomposition
is inferred merely from that name.

### Finite divisor candidates

Source:
[Mathlib/NumberTheory/Divisors.lean](https://github.com/leanprover-community/mathlib4/blob/e4c91783ca8e6a7c693ae624ade32fd22d4e43c1/Mathlib/NumberTheory/Divisors.lean).
Blob `442b660cf4ab74a220c688e91e59762eb82ad68a`.

```lean
theorem Nat.mem_divisors {m : ℕ} : n ∈ divisors m ↔ n ∣ m ∧ m ≠ 0

theorem Nat.one_mem_divisors : 1 ∈ divisors n ↔ n ≠ 0

theorem Nat.pos_of_mem_divisors {m : ℕ} (h : m ∈ n.divisors) : 0 < m
```

The file also provides `Nat.primeFactors_eq_to_filter_divisors_prime`,
which identifies the finite prime-factor carrier with the prime filter of
the divisor carrier. The old guessed path `Mathlib/Data/Nat/Divisors.lean`
returned 404; the source above is the actual pinned path.

### Maximality

Source:
[Mathlib/Data/Finset/Max.lean](https://github.com/leanprover-community/mathlib4/blob/e4c91783ca8e6a7c693ae624ade32fd22d4e43c1/Mathlib/Data/Finset/Max.lean).
Blob `9b281484b8f465846713498a0e86b69e8dd0e8b4`.

```lean
theorem Finset.max'_mem (s : Finset α) (H : s.Nonempty) : s.max' H ∈ s

theorem Finset.le_max' (s : Finset α) (x : α) (H2 : x ∈ s) :
    x ≤ s.max' ⟨x, H2⟩
```

The ambient assumption is `[LinearOrder α]`; here `α=ℕ`. Proof irrelevance
allows the alternative nonemptiness witness in `le_max'` to be identified
with the chosen one. `Finset.exists_max_image` is another public option if
one prefers an existential maximum rather than naming `max'`.

### Detect a common prime and cancel coprime factors

Source:
[Mathlib/Data/Nat/Prime/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/e4c91783ca8e6a7c693ae624ade32fd22d4e43c1/Mathlib/Data/Nat/Prime/Basic.lean).
Blob `e059d0ae408fdf5dcf90e34afbcc397a2f880a9b`.

```lean
theorem Nat.Prime.not_coprime_iff_dvd {m n : ℕ} :
    ¬Nat.Coprime m n ↔ ∃ p, Nat.Prime p ∧ p ∣ m ∧ p ∣ n
```

This theorem's namespace is literally `Nat.Prime`; it does not require a
prior hypothesis that `m` or `n` is prime. The same source uses
`Nat.Prime.dvd_mul` for the prime-divisor-of-product step.

Source:
[Mathlib/Data/Nat/GCD/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/e4c91783ca8e6a7c693ae624ade32fd22d4e43c1/Mathlib/Data/Nat/GCD/Basic.lean).
Blob `67090bcc09ac64376fe015eff09fc221ee258eaf`.

```lean
theorem Nat.Coprime.dvd_mul_right {m n k : ℕ} (H : Nat.Coprime k n) :
    k ∣ m * n ↔ k ∣ m

theorem Nat.Coprime.dvd_mul_left {m n k : ℕ} (H : Nat.Coprime k m) :
    k ∣ m * n ↔ k ∣ n
```

These give uniqueness once the actual smooth-support predicate proves
`nu1.Coprime n2` and `nu2.Coprime n1`. They do not justify simply dropping
the coprime conditions in the packet mass.

## Actual target and acceptance

Use the unchanged `f041ActualBeta a k S i y p₁ t H p` on its actual
finite nonzero dyadic/sign carrier `T`. Form the finite smooth divisor
index from the union of `q.1.natAbs.divisors` over `q∈T`. Each fibre
requires both `nu | q.1.natAbs` and
`(q.1.natAbs / nu).Coprime a.residue.natAbs`. The exact desired result
is equality of the sum of these fibres' squared masses with the original
actual squared mass. This supplies the arithmetic step used after the
exceptional `(A*nu)^theta` cancellation.

The new target is accepted only after exact actual coefficient/support
identities, source build at the project pin, and the project's axiom and
independent kernel gates. The source checks here contribute **0** compiled
ancestors, **0** new finite numerical IDs, and **0** root closures.
