# P3.1 outer-Fourier bridge continuation — 2026-11-29

Source checkpoint: `a36d8e9fb90c4bd6860acc6ea702f8736d9c6b7c`.
This is **staged, not accepted**: P3 compiler returned HTTP 429, and
the new Lean module has **not** undergone strict compilation, kernel replay,
or axiom audit. Therefore it must remain blue, not green.

## Accomplished source work

`ImbalancedChen/Part3ActualOuterFourierTail.lean` adds a finite two-branch
normalization and finite weighted-sum bridge. For a finite `s ⊆ ℤ²`,
nonnegative weights `a`, and branch errors `E₀,E₁` with both
`‖Eₛ(ν)‖ ≤ T`, its intended conclusion is

```text
∑ ν ∈ s, a ν * ‖(E₀ ν + E₁ ν) / 2‖ ≤ T * ∑ ν ∈ s, a ν.
```

The normalization preserves the actual half-sum, rather than replacing it
with an unlicensed positive expression. It does **not** supply the original
coefficient ℓ¹ theorem or assert that the infinite difference series is
summable.

## The actual next imports and obligations

1. Source-qualify the genuine `P3ActualLogAdapterSourceOnly.coeff` and
   `coeff_l1_original_five` from the archived
   `docs/part3-distribution/p31-actual-mass-budget-20261127/upstream/Part3ActualSeparatedRowLogModeSupplier.lean.txt`.
   Existing `Part3ActualModeCoefficientNormsCore` has the original mode
   coefficient machinery but does **not** yet own the ℓ¹ coefficient bound.
   Recover only the minimal original fragment and real dependencies; avoid
   reintroducing unrelated donor declarations.
2. Specialize the already accepted
   `ActualModeUniformTail20261127.actualMode_sixSmoothMass_uniform_power_tail`
   for `negative=false` and `negative=true`, **at the same fixed**
   `r,K`, exact positive block, tag, root and residue. Define the literal
   complex differences `E₀,E₁`.
3. Apply the finite bridge with
   `a ν = ‖P3ActualLogAdapterSourceOnly.coeff e D (e.scale ^ η) tag ν‖`.
   This gives all finite subset bounds with no extra loss of 2.
4. Use the genuine coefficient supplier's `Summable` proof and its budget
   `16 * fourierCost b * e.scale ^ (5*κ) /
     (1 + lambda e D tag.1)^b`.
   Pass from the finite estimates to the full nonnegative `tsum` and
   its explicit budget. The resulting bound should be
   `K * e.scale ^ (-L') * [original coefficient budget]`, with
   `L'` chosen **before** the varying atom and modes. Do not mix the
   Fourier-decay index `b` with derivative order `r`.
5. Only then compare the real part of the original mode mass with the
   complex truncated expression. Handle the full Cauchy coefficient mass
   and downstream support-row reconstruction separately.

## Critical boundaries

The result is still only for one fixed tag/root/residue. It does not
discharge sums over original carriers, the physical y=0 difference, the
completed m=0 lane, original signedError, or external spectral J/A inputs.

Do not change the accepted 85 providers, add `sorry`/`admit`/new axioms,
or mark P3.1 complete because the finite bridge compiles. Source of the
previous accepted handoff:
`docs/part3-distribution/p31-family-scale-budget-20261127/NEXT_HANDOFF.md`.
