import ImbalancedChen.P3BActualTaggedRegularMedium
import Lean

open ImbalancedChen ImbalancedChen.Part3 Finset
open ImbalancedChen.P3BActualMediumFamily ImbalancedChen.P5Z.HBRightClosedDyadicRoles
open ImbalancedChen.P3BActualTaggedRankTwo ImbalancedChen.P3BActualTaggedUnitSlots
open ImbalancedChen.P3BActualTaggedHighRank ImbalancedChen.P3BActualTaggedGroupTensor
open ImbalancedChen.P3BActualTaggedRegularMedium ImbalancedChen.P5Z.ActualCompactWeightedSlots
open scoped BigOperators Classical

example {K cap : ℕ} {b trim width ζ w ell tau : ℝ} (s : Row K b trim width ζ)
    (owner : Block) (hN : 2 ≤ s.N) (hell : ell ≤ 1/1000)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    let N := s.N
    let z := (N:ℝ)^(19/96:ℝ)
    let L := (N:ℝ)^ell
    let d := s.ownerAtom owner
    let Q := P4AUpperTaggedBetaAttachment.support N cap w z
    let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
    (∑ q ∈ Q \ paidModuli N cap w z with ∀ j, ¬unitSlotLegal N ζ d j q,
      (ρ q : ℂ) * d.discrepancy q) =
        ∑ key ∈ highCells keep tag N cap w z tau,
          regularCellError N cap w z tau L ζ tag key d := by
  intro N z L d Q ρ
  rw [sum_filter]
  simpa only [regularCellError, signedSmall, word, List.length_map, mul_ite, mul_zero, ite_and]
    using sum_nonpaid_tagged_eq_cells hN hell keep tag
      (fun q => if ∀ j, ¬unitSlotLegal N ζ d j q then d.discrepancy q else 0)

#print axioms ImbalancedChen.P3BActualTaggedRegularMedium.eventually_tagged_regular_cell_owner_saving

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P3BActualTaggedRegularMedium.eventually_tagged_regular_cell_owner_saving]
  let accepted : Array Name := #[
    `ImbalancedChen.P3BActualTaggedGroupTensor.tagged_cell_three_groups,
    `ImbalancedChen.P3BActualTaggedPhysicalCut.grouped_residual_cut_modes,
    `ImbalancedChen.P5Z.ActualCompactWordMediumReturn.eventually_actual_squarefree_tensor_saving,
    `ImbalancedChen.actualPrimeSlotBox_product_sum_perm,
    `ImbalancedChen.P5Z.ActualCompactWeightedSlots.norm_coefficient_le_one,
    `ImbalancedChen.P5Z.ActualCompactWeightedSlots.norm_attached_coefficient_le_one,
    `ImbalancedChen.P5Z.ActualCompactWeightedSlots.attached_coefficient_active]
  for n in accepted do
    unless (env.find? n).isSome do throwError "Missing frontier {n}"
  let projectName := fun n : Name =>
    match env.getModuleIdxFor? n with
    | some idx => (`ImbalancedChen).isPrefixOf env.header.moduleNames[idx]!
    | none => false
  let namesJson := fun ns : Array Name => Json.arr (ns.map (fun n => Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing dependency {n}"
    let typeConstants := ci.type.getUsedConstants
    let proofValueConstants := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson typeConstants),
      ("proof_value_constants", namesJson proofValueConstants),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in typeConstants ++ proofValueConstants do
      if projectName d && !seen.contains d && !accepted.contains n then pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("accepted_frontier", namesJson accepted), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f043_tagged_regular_medium_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_TAGGED_REGULAR_MEDIUM_GRAPH_WRITTEN nodes={nodes.size}"

