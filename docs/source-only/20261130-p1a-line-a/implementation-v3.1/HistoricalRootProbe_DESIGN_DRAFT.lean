/-! F031 V3.1 isolated design validation. Not accepted.
Task 87a4b1dab4cc45899ed6708836f51f39 timed out (120s, exit 137)
before any check output. This is the exact probe source, not production code.
Split TableBatch0098b from root validation before retrying. -/
import TableBatch0098b
import TGeneric
import NGeneric
import ImbalancedChen.P4AOriginalCertificateFiniteEndpoint
open ImbalancedChen
open P2HistoricSieveTableSemantics P2OriginalCompactPrimitive2DFast
open P2OriginalCompactPrimitive2DCheckedRows
open F031V31
open P2OriginalCompactOriginalCertificateAcceptance
open P4AOriginalCompactCertificateConsumer P4AOriginalCompactIntegerPartition
open P4AOriginalCompactConcretePartition
open P4AOriginalCertificateBaseCost P4AOriginalCertificateFiniteEndpoint
namespace F031V31DesignProbe
theorem hist71 (k : ℕ) (hk : k < 128) :
    lookup tableArray (idx 71 k) = lookup F031CheckedRows.rows0071 k := by
  have hle : idx 71 k ≤ 41984 := by unfold idx; omega
  have hn : ¬ idx 71 k ≤ 41856 := by unfold idx; omega
  have hoff : idx 71 k - 41856 - 1 = k := by unfold idx; omega
  calc
    lookup tableArray (idx 71 k) = F031CheckedRows.reader0071 (idx 71 k) :=
      F031CheckedRows.prefix0071 _ hle
    _ = lookup F031CheckedRows.rows0071 k := by
      simp only [F031CheckedRows.reader0071, extendRows, if_neg hn, hoff, lookup]
#check F031V3Construction.table_41985
#check F031V3Construction.table_45440
#check originalCompactThird_le_frozen_compact_upper
#check original_four_costs_le_baseUpper_sum
#check original_four_costs_lt_readable_bound
#check exists_original_certificate_finite_positive_endpoint
#print axioms hist71
#print axioms F031V3Construction.table_45440
end F031V31DesignProbe
