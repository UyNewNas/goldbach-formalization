import ImbalancedChen.P2OriginalSaving16Full87SourceBinding
import ImbalancedChen.P2OriginalSaving16CellOwnership
import ImbalancedChen.P4AOriginalFull87SourcePrimeTests

/-!
The original G16 integral, on all fourteen original ascending source cells,
is exactly their sum in the original Full87 source dictionary.

This reuses the original region integral theorem and the exact original
source-row and cap identities. The statement is shared by both stages.
No numerical floor, simplex archive, retained policy, or density endpoint
is asserted here. Build and dependency evidence are recorded separately.

Pinned source: goldbach-formalization@ffa1886656a1bd9f47dde64fdddccabf60fbe898.
Use the accepted verification overlay for P2OriginalSaving16CellOwnership:
  git blob 10c5105aa6b74e8aab75136b811c128c649157a2
  SHA256 40dcfbc5306607d2a7d5977356ae7f84d104a86b28d2f7302d0fdedbc14890c4.
The original Full87SourceBinding source has git blob
  520ae073a8a4615158dc638fc82f2affb58cb467.
Its finite source-row identity and this module require their own acceptance.
-/

namespace ImbalancedChen.P2OriginalSaving16Full87Integral

noncomputable section
open scoped Classical BigOperators
open MeasureTheory
open P2OriginalSaving16Full87SourceBinding
  (atlasCell atlasCell_bijective sourceCell sourceRows_iff_full87_source
    source_selected_and_cap)
open P2OriginalSaving16FourteenPhysicalAtlas (cell region)
open P2OriginalAscendingEighthCapDictionary (sourceDensity)
open P4AOriginalFull87StrictActionTrim (sourceSet sourceSet_measurable)
open P4AOriginalFull87EighthKernelControl (kernel residual)
open P4AOriginalFull87SourcePrimeTests (cellIntegral)

/-- Every original G16 cell has the same domain and kernel in Full87. -/
theorem original_cell_integral_eq_full87 (i : Fin 14) :
    (∫ t in cell (atlasCell i), sourceDensity t) =
      cellIntegral (sourceCell i) := by
  have hs : cell (atlasCell i) = sourceSet (sourceCell i) := by
    ext t
    exact sourceRows_iff_full87_source i t
  rw [hs]
  change (∫ t in sourceSet (sourceCell i), sourceDensity t) =
    ∫ t in sourceSet (sourceCell i), kernel (sourceCell i) t
  apply setIntegral_congr_fun (sourceSet_measurable _)
  intro t ht
  obtain ⟨_, hM, hR⟩ := source_selected_and_cap i t
    ((sourceRows_iff_full87_source i t).mpr ht)
  rw [kernel, P4AOriginalFull87EighthKernelControl.residual, hR, hM]
  rfl

/-- Exact identity for the whole original G16 integral. Original source
IDs are 0,1,2,3,4,5,6,8,9,10,11,12,13,14; seed7 is not among them. -/
theorem original_region_integral_eq_full87_sum :
    (∫ t in region, sourceDensity t) =
      ∑ i : Fin 14, cellIntegral (.remaining (.ascending i)) := by
  rw [P2OriginalSaving16CellOwnership.region_integral_eq_sum_cells]
  symm
  refine Finset.sum_bij (fun i _ => atlasCell i) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_univ _
  · intro i _ j _ hij
    exact atlasCell_bijective.1 hij
  · intro c _
    obtain ⟨i, hi⟩ := atlasCell_bijective.2 c
    exact ⟨i, Finset.mem_univ _, hi⟩
  · intro i _
    exact (original_cell_integral_eq_full87 i).symm

end
end ImbalancedChen.P2OriginalSaving16Full87Integral

#print axioms ImbalancedChen.P2OriginalSaving16Full87Integral.original_cell_integral_eq_full87
#print axioms ImbalancedChen.P2OriginalSaving16Full87Integral.original_region_integral_eq_full87_sum
