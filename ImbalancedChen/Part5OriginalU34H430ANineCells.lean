import ImbalancedChen.Part5OriginalU34H430FirstCellPhysical
import ImbalancedChen.Part5OriginalU34H430SecondCell
import ImbalancedChen.Part5OriginalU34H430ThirdCell
import ImbalancedChen.Part5OriginalU34H430AChunk1
import ImbalancedChen.Part5OriginalU34H430AChunk2

/-! The nine complete U3-A positive original H248->H430 table atoms,
including the short crossing cell ending at the manuscript v envelope
switch mu=25/128. This is a certified sum of nine *physical table
integrals*, not yet the full interval telescoping or the h34 AP count. -/

namespace ImbalancedChen.Part5UpperTables.OriginalU34

noncomputable def U3_A_nine_positive_atom_gains : ℝ :=
  (∫ t in (83/500 : ℝ)..(21167/125000 : ℝ), branchTableGain mainResidual t) +
  (∫ t in (21167/125000 : ℝ)..(2698/15625 : ℝ), branchTableGain mainResidual t) +
  (∫ t in (2698/15625 : ℝ)..(22001/125000 : ℝ), branchTableGain mainResidual t) +
  (∫ t in (22001/125000 : ℝ)..(22418/125000 : ℝ), branchTableGain mainResidual t) +
  (∫ t in (22418/125000 : ℝ)..(22835/125000 : ℝ), branchTableGain mainResidual t) +
  (∫ t in (22835/125000 : ℝ)..(23252/125000 : ℝ), branchTableGain mainResidual t) +
  (∫ t in (23252/125000 : ℝ)..(23669/125000 : ℝ), branchTableGain mainResidual t) +
  (∫ t in (23669/125000 : ℝ)..(24086/125000 : ℝ), branchTableGain mainResidual t) +
  (∫ t in (24086/125000 : ℝ)..(25/128 : ℝ), branchTableGain mainResidual t)

theorem U3_A_nine_positive_atom_gains_gt :
    (9/1000000000 : ℝ) < U3_A_nine_positive_atom_gains := by
  unfold U3_A_nine_positive_atom_gains
  linarith only [
    first_U3_A_real_table_gain_integral_gt,
    second_U3_A_real_table_gain_integral_gt,
    third_U3_A_real_table_gain_gt,
    U3_A_cell196_real_table_gain_gt,
    U3_A_cell195_real_table_gain_gt,
    U3_A_cell194_real_table_gain_gt,
    U3_A_cell193_real_table_gain_gt,
    U3_A_cell192_real_table_gain_gt,
    U3_A_cell191_real_table_gain_gt]

end ImbalancedChen.Part5UpperTables.OriginalU34

