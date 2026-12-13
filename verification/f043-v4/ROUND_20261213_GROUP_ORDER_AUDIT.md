# F043 round 37: actual group order audit

Cap task b71391012a944e2293db36289a5b1f04 still QUEUED when checked. HB window submission rejected (queue full). No new compile acceptance; cumulative 71/81.

## Actual group interface (F043.6 / F043.word.rev1)

Reviewed dev sources:
- ActualFrozenSlotCoefficientRegrouping.lean blob d353f59d377d98d9f6ba2ffe35bb4d3878aee94a, especially actualFrozenSelectedPair_signed_regroup, actualFrozenSelectedPair_group_support and actualPrimeSlotBox_product_sum_perm.
- ActualPrimeFineWordMultiplicity.lean blob afcfc74df62afd00a5aa461c888450fc9c2bdfcc.
- ActualPrimeFineLabelSortedSelector.lean blob 0762841d34a9294aa17cab178c2017c20bd6db0d.
- F043V4ThreeGroup and F043V4FineWordOneBound on work/f043-v4-roles-20261213.

The historical actual selected-pair partition supplies a Perm of the concatenation of the three original whole-box slot lists. It does NOT in this interface assert each list is weakly descending. The historical actualFrozenSelectedPair_signed_regroup uses group length factorials, whereas V4 requires actual per-label factorials. Do not silently reuse the old normalized coefficient as the new gamma.

Exact next binding:
1. For arbitrary input lists J and K with J.Perm K, apply actualPrimeSlotBox_product_sum_perm to the real-valued indicator H_n(u)=if u=n then 1 else 0. Both sums equal the full product fibre cardinality, yielding invariance of actualPrimeTupleCoefficient under the permutation.
2. The word multiplicity is the finite product over J.toFinset of factorial (J.count i). Perm preserves the carrier and every count, hence M_J=M_K.
3. Take K=J.mergeSort (>=). Its weakly descending order is a theorem, not a new assumption on a real group. Transfer fineWordGamma_mem_Icc to J using (1) and (2).
4. Instantiate actualThreeGroup_normalized with the exact actualFrozenSelectedPairSlots and its existing Perm witness. The three gammas use per-label factorials, support remains on the unchanged actual group product carriers (actualFrozenSelectedPair_group_support), and the signed external scalar retains the full-word divisor. This is only the unrestricted whole-box tensor identity.
5. Marked queries still need the physicalOrders precedence relation and actual admissible order weights. No unrestricted whole-box identity proves the restricted-role weighted identity. In particular, neither sorting nor a residual factorial grants a free marked-slot factor.

No new candidate declarations this round; this note identifies the concrete bridge and its sources so the existing compiled finite lemmas can be consumed without expanding scope. Do not mark any F node accepted on the basis of this audit.
