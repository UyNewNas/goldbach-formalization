# 1106 pure rational scalar acceptance — exact Lean proof

**New source** `ImbalancedChen/Short1106Scalars.lean`, imported by the minimal `ImbalancedChen.lean` root.

- F034–F036 / F103: the exact `E_up` and `u` fractions in 1106 `numerical-appendix.tex` are definitions; `short_1106_upper_strict_scalar_margin` proves `K-E_up-2u > 96522/10^12 = 9.6522×10⁻⁸`.
- F091–F092 / F099 / F102: exact `R_base`, `B_base`, `Δ` definitions; `short_1106_lower_strict_scalar_margin` proves `R_base+Δ - 2(B_base+Δ/8)-c > 49061/10^13 = 4.9061×10⁻⁹`.
- Compilation: Lean 4.33.0-rc1 direct source elaboration, exit code 0 on `/workspace/dev-compile-p3` pinned Mathlib. Both `#print axioms` outputs: `[propext, Classical.choice, Quot.sound]`.

**Scope separation**: these are strict comparisons between *literal rational values*, not proofs that those values are rigorously valid upper or lower bounds of the real integral functionals, numerical certificates, complete 17,572-cell semantics or actual physical sieve coefficients. P1/P2/P5 real supplier proofs remain outstanding. No new external theorem or unchecked axiom is used.
