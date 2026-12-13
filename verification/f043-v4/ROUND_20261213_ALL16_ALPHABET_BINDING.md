# F043 round 47: actual ALL16 common alphabet binding

Task ee71f108609740bbbcfd95e4edea0914 submitted successfully, queued at last check. Eight candidate declarations, no new compile evidence. Series remains 82/90.

Actual source files on dev (historical source-only, no inherited acceptance):
- docs/source-only/20261028-resume-30d/coefficient_signed/P5All16FineMeshGateScalar.lean, blob ff532e58d25e9ffcfff9e0b5be4010482712b8e7. Its mesh_alphabet_eq_original_intersection explicitly proves the equality of the original half-open alphabet at tau=1/(m+1) intersected with the unchanged physical rough set.
- docs/source-only/20261028-resume-30g/coefficient_signed/P5All16MarkedCommonFineSource.lean, blob d466291241d28c3b2963a0a3f19dee0736e88d58. Lines 67–85: commonAlphabet N m = meshPrimeAlphabet N N 1 N m; fullWord a j = List.ofFn a ++ List.ofFn j; occurrenceLabels a j = Sum.elim a j on Fin 4 ⊕ Fin r.
- ImbalancedChen/ActualPrimeDisjointLabelProducts.lean: mem_actualPrimeFineLabelFinset, actualPrimeFineLabelFinset_disjoint.

Concrete next bridge:
1. For each native label i use A_i = roughPrimeFinset N N 1 N ∩ actualPrimeFineLabelFinset N (1/(m+1)) i.val. Never replace A_i by the un-intersected carrier without a proof of equality on the specific label. Upper endpoint N is strict; this matters for the terminal cell. 
2. Preserve native occurrence indices Fin 4 ⊕ Fin r and their labels through the index equivalence with Fin (4+r). The full label word is the original concatenation, not the sorted numeric label word unless transported by a permutation.
3. For fixed squarefree full product, enumerate assignments with the actual alphabet A_i and order of the nativeWord. The previously compiled physicalOrders uses the unrestricted actualPrimeFineLabelFinset; either prove equality on the relevant support or retain the physical intersection explicitly in a specialization. Do not erase it.
4. On a certified native WholeCell the marked and residual cross cutoffs separate their prime values, but for a general query or a cell crossing a gate this cannot be assumed without native source membership. Consume actual source predicates and retain uncovered source separately.
5. Use actual rowCoefficient and its residual sign/beta equality on each admissible assignment; retain e outside the rough prime word and use complete physical modulus e * fullPrefix * d. An old residual factorial scalar is only licensed with an actual count and equal-attachment proof.

This is an exact source/API audit, not a new Lean declaration or a compiled proof of the bridge. No F node is accepted by this audit.
