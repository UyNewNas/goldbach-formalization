import ImbalancedChen.P3BMarkedWholeBoxTensor
import Lean

#print axioms ImbalancedChen.Part3.MarkedWholeBoxTensor.abs_groupCoefficient_le_one
#print axioms ImbalancedChen.Part3.MarkedWholeBoxTensor.abs_attachedGroupCoefficient_le_one
#print axioms ImbalancedChen.Part3.MarkedWholeBoxTensor.groupSupport_coprime_target
#print axioms ImbalancedChen.Part3.MarkedWholeBoxTensor.attachedGroupSupport_coprime_target
#print axioms ImbalancedChen.Part3.MarkedWholeBoxTensor.four_marked_physical_row_tensor

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.MarkedWholeBoxTensor.abs_groupCoefficient_le_one, `ImbalancedChen.Part3.MarkedWholeBoxTensor.abs_attachedGroupCoefficient_le_one, `ImbalancedChen.Part3.MarkedWholeBoxTensor.groupSupport_coprime_target, `ImbalancedChen.Part3.MarkedWholeBoxTensor.attachedGroupSupport_coprime_target, `ImbalancedChen.Part3.MarkedWholeBoxTensor.four_marked_physical_row_tensor]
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
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f043_marked_tensor_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_MARKED_TENSOR_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"


open ImbalancedChen ImbalancedChen.Part3.MarkedWholeBoxTensor

example (N cap : ℕ) (w L : ℝ) :
    beta N cap w L 1 = actualSmallRosserMinus N cap w L := by
  norm_num [beta]

example (N cap : ℕ) (w L : ℝ) :
    beta N cap w L 2 = actualSmallRosserPlus N cap w L := by
  norm_num [beta]

example (B : Unit → Finset ℕ) (V : ℕ → ℝ) :
    groupCoefficient B V [] 1 = 1 := by
  norm_num [groupCoefficient, actualNormalizedPrimeTupleCoefficient,
    actualPrimeTupleCoefficient, actualPrimeSlotBox, primeWeight]
  have h : ({[]} : Finset (List ℕ)).filter (fun ps => ps.prod = 1) = {[]} := by
    apply Finset.filter_eq_self.mpr
    intro ps hps
    rw [Finset.mem_singleton] at hps
    subst ps
    rfl
  simp only [h, Finset.card_singleton]

example (B : Unit → Finset ℕ) (V : ℕ → ℝ) :
    groupCoefficient B V [] 2 = 0 := by
  norm_num [groupCoefficient, actualNormalizedPrimeTupleCoefficient,
    actualPrimeTupleCoefficient, actualPrimeSlotBox]
