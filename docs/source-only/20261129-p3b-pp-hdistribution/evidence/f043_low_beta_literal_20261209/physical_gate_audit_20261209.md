# F043 L13.4 — physical gate audit, 2026-12-09

S1 b=3/4; baseline cf80c9b244f1e49aeb4d018af333aa8d93bd9f86. No new F IDs, source mathematical assumptions or modified declarations.

## Exact failed predicate
P3BActualTaggedRegularSum.lean:21–44: for a key in highCells, exclusion from physicalEligibleCells is exactly failure of physicalRegularBox OR Nonempty LegalPartition. The former (P3BActualTaggedRegularMedium.lean:35–38) requires tag ps.prod = key.1 for every squarefree tuple in the entire physicalIndexedBins word box. The latter requires a permutation of all original slots into three groups, endpoints E1,E2,E3 (small attachment L included only in E3), each >=1, product < N, and all four NumericGates.

Actual compiler #print task b02e1b22ea194fdc83660aa2e3d94789 exit 0 confirms preservesFirst only compares tag(p*q) with tag(r*s) for ordered pairs from roughPrimeUniverse, requiring keep[p]=keep[r]. It does not constrain tags of rank>=3 products. The inner compiler tests the cell subset of rawSupport; outer tests nonempty intersection. One cannot infer fixed history on the whole high-rank box solely from preservesFirst. This is a missing interface implication, not a witnessed failure of a concrete actual policy.

NumericGates #print task 20be6b89c9bf4c62b8fba69c243e1602 printed all four inequalities (exit 1 from unrelated unknown namespace probe; corrected preservesFirst probe succeeded):
E1 < U*x^(-s);
U^2 E2 E3^2 < x^(1-8s);
N^(7/32) U E1 E2^5 E3^2 < x^(2-15s);
U^(23/16) E1 E2^(73/16) E3^(39/16) < x^(2-15s).
s=zeta/2000. Existing high_cell_upper_endpoint gives an original raw witness e with same label and endpoint product <= N^(tau*rank)*e; this is not a full/selected-square or partition witness.

## Exact diagnostic: scalar carrier cap insufficient
At x=N, U=N^(1/4), L=1 and three abstract endpoints N^(19/100), their product N^(57/100) lies above N^(191/384) and below N^(299/500), and each exponent is below 19/96. Even at relaxed s=0 no assignment of the 3 slots to 3 groups passes. If first group contains >=2 slots, gate 1 fails. If first is empty, gate 2 fails since b+2c>=.57>.5. If first contains one, gate 2 forces third empty (otherwise b+2c>=.57); then second has two slots, and gate 3 exponent = 7/32+1/4+19/100+5*(38/100)=2.55875>2. Positive s only tightens the constraints. Python exact Fraction enumeration task de1ac062ba9c4003b0f5d49b2dc0244d exit 0, all 10 distinct exponent triples checked, 0 pass. This is a counterexample to implication from coarse scalar caps, NOT a concrete retained sieve modulus or counterexample to frozen manuscript: the third full-square exponent is .76 > .598. No certified actual numerical coverage gained.

## Source-prescribed repair direction
Frozen coefficient-appendix.tex b09e5791235ea2249ebc100db9d728251b276efa, coef:full-squares, coef:selected-squares, coef:three-monomials, coef:tensor-identity, coef:parameter-order: finite coarse history frozen first, refine whole atoms on compact positive reserves; full/selected squares and selected subset admissibility (or W initialization) give greedy capacities A=U*x^-zeta, D=x^(q0*ell), selected x^bI, residual D/(A*x^bI), special C<1 branch. Small attachment and endpoint mesh consume explicit reserves. No need to use artificial far product cut if the same signed full atom is paid directly.

L13.4 source-level gate classification complete; actual failing branch occupancy not established. L13.5 next: obtain concrete raw retained witness from high_cell_upper_endpoint, inspect actual keep/tag policy supplier, prove history constancy or exact original finite atom refinement with unchanged physical rho, then map full/selected squares and admissibility to existing greedy partition provider. Do not claim cap or rank-2 preservation suffices. Do not create generic counterexample Lean framework or duplicate centralization. If actual coverage fails, retain exact uncovered contribution and L14. No new strict Lean proof, no kernel closure, no new F formula closed, F041/F043 still OPEN; independent kernel/Release verification of prior local nodes pending.
