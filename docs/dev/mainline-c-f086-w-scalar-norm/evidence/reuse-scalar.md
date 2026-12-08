# Mainline C scalar reuse — read-only findings

Scope: same actual selected W row and the same C8/C7 mesh. Coarse external scalar bound only. No roundedWBins, Dwell coefficients, stronger scalar ≤ 1 claim, analytic closure, or new generic multinomial framework.

## Source identity

Project sources inspected at commit `360396d9dbad94a75fc324829b38d41ef1ca410f`.
Mathlib APIs inspected at pinned commit `e4c91783ca8e6a7c693ae624ade32fd22d4e43c1`.
All source copies are in `work10/old-sources` or `work10/reuse-sources`.
No proof file edited and no compiler or Git mutation used by this agent.

## Actual quantity

For each existing outer rank/atom pair (r, J), the exact external coefficient in C8 is

```lean
c r J *
  (actualPrimeLabelBlocksFactorial (g1 r J) : ℝ) *
  (actualPrimeLabelBlocksFactorial (g2 r J) : ℝ) *
  (actualPrimeLabelBlocksFactorial (g3 r J) : ℝ)
```

Here `c r J` is the original sign `(-1 : ℝ)^r` divided by the product of factorials of the repeated rough-label counts, and `g1/g2/g3` are `groupBlocks` of the three actual occurrence lists mapped by `occurrenceLabel`.

The sufficient atomwise bound is `(((r + 4).factorial : ℕ) : ℝ)^3`.
The sufficient fixed total constant is the sum of this bound over the exact existing finite outer ranks and cells. It is allowed to depend on the chosen mesh, which is selected before N. No separate atom-cardinality bound is needed.

## Key quantifier constraint

C8 `exists_actual_outerSigma_all_rank_mesh_W` returns an existential mesh, but does not expose the numerical hmesh budget used internally in C7. Therefore a scalar proof downstream of C8 must not assume that budget.

`W_whole_atom_occurrence_partition` needs an actual Trace hypothesis; `complete_correct` supplies one only under numerical/geometric premises. There is no unconditional complete Trace helper in the inspected residual completion source.

Root is implementing the small private length invariant for the actual `run/finish/complete` algorithm. This makes the scalar bound hold for every mesh and supplies the required bound on the three actual group lengths.

## Exact reusable factorial bound APIs

### Pinned Mathlib: Algebra/BigOperators/Group/Finset/Basic.lean

```lean
namespace List

theorem prod_toFinset {M : Type*} [DecidableEq ι] [CommMonoid M] (f : ι → M) :
    ∀ {l : List ι} (_hl : l.Nodup), l.toFinset.prod f = (l.map f).prod

@[simp]
theorem sum_toFinset_count_eq_length [DecidableEq ι] (l : List ι) :
    ∑ a ∈ l.toFinset, l.count a = l.length

end List
```

The alternate multiset API exists but is unnecessary:
`Multiset.toFinset_sum_count_eq`.

### Pinned Mathlib: Data/Finset/Sort.lean

For the actual relation and its standard Nat instances:

```lean
Finset.sort_nodup
Finset.sort_toFinset
```

Usage:

```lean
word.toFinset.sort_nodup (· ≤ ·)
```

and `Finset.sort_toFinset` simplifies the sorted list's toFinset back to `word.toFinset`.

### Pinned Mathlib: Data/Nat/Factorial/BigOperators.lean

```lean
namespace Nat

theorem prod_factorial_pos (s : Finset α) (f : α → ℕ) :
    0 < ∏ i ∈ s, (f i)!

theorem prod_factorial_dvd_factorial_sum (s : Finset α) (f : α → ℕ) :
    (∏ i ∈ s, (f i)!) ∣ (∑ i ∈ s, f i)!

end Nat
```

Thus `Nat.le_of_dvd (Nat.factorial_pos _) ...` is enough. No multinomial definition or new generic factorial lemma is required.

## Minimal groupBlocks helper sketch

The following sketch was source-checked against exact API statements, but deliberately not compiled by this agent:

```lean
private theorem groupBlocks_factorial_le (word : List ℕ) :
    actualPrimeLabelBlocksFactorial (groupBlocks word) ≤ word.length.factorial := by
  have hp :
      actualPrimeLabelBlocksFactorial (groupBlocks word) =
        ∏ i ∈ word.toFinset, (word.count i).factorial := by
    simpa only [actualPrimeLabelBlocksFactorial, groupBlocks, List.map_map,
      Function.comp_apply, Finset.sort_toFinset] using
      (List.prod_toFinset (fun i : ℕ => (word.count i).factorial)
        (word.toFinset.sort_nodup (· ≤ ·))).symm
  rw [hp]
  simpa only [List.sum_toFinset_count_eq_length] using
    (Nat.le_of_dvd
      (Nat.factorial_pos (∑ i ∈ word.toFinset, word.count i))
      (Nat.prod_factorial_dvd_factorial_sum word.toFinset word.count))
```

Fully qualify `groupBlocks` with `ImbalancedChen.P5Z.OriginalWWholeAtomNormalized` if its namespace is not open.

The original module's `groupBlocks_word` is private. This helper avoids copying or exposing that proof.

## Remaining scalar assembly

1. Actual algorithm conserves total list length r + 4, hence each of left/middle/right has length at most r + 4. Mapping by `occurrenceLabel` preserves length.
2. Apply `groupBlocks_factorial_le`, then `Nat.factorial_le` for each actual group. Cast to ℝ.
3. The original repeated-label denominator is a positive natural by `Nat.prod_factorial_pos`, hence at least 1 as a real.
4. `|(-1 : ℝ)^r| = 1`, so the absolute original c coefficient is at most 1.
5. Multiply the three nonnegative factorial bounds, obtaining the sufficient cube-factorial bound for the exact actual scalar.
6. Sum that inequality over precisely the C8 rank and outer-cell sets.
7. Select C immediately after the C8 mesh, before N, preserving the same mesh and the complete original W formula.

No retained rough-test / squarefreeness / sign / label reconstruction premise may be dropped or replaced in the final wrapper; those remain inherited from the original accepted W identity.
