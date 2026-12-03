import ImbalancedChen.P3BMarkedModulusCollision
import Lean

#print axioms ImbalancedChen.P5Z.RoughSquareWeightedBudget.rough_square_kernel_budget
#print axioms ImbalancedChen.P5Z.RoughSquarePowerPayment.eventually_presieve_kernel_power_payment
#print axioms ImbalancedChen.Part3.MarkedModulusCollision.norm_signedError_sub_squarefree_le
#print axioms ImbalancedChen.Part3.MarkedModulusCollision.eventually_norm_signedError_sub_squarefree_log_saving
#print axioms ImbalancedChen.Part3.MarkedModulusCollision.eventually_marked_tensor_remove_squarefree

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.P5Z.RoughSquareWeightedBudget.rough_square_kernel_budget, `ImbalancedChen.P5Z.RoughSquarePowerPayment.eventually_presieve_kernel_power_payment, `ImbalancedChen.Part3.MarkedModulusCollision.norm_signedError_sub_squarefree_le, `ImbalancedChen.Part3.MarkedModulusCollision.eventually_norm_signedError_sub_squarefree_log_saving, `ImbalancedChen.Part3.MarkedModulusCollision.eventually_marked_tensor_remove_squarefree]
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
  liftIO <| IO.FS.writeFile "f043_marked_collision_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_MARKED_COLLISION_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"

open ImbalancedChen.Part3

example : finiteProductKernel 49 60 60 = (1 : ℂ) - 1 / 42 := by
  have hc : Nat.Coprime 60 49 := by decide
  have hm : Nat.ModEq 49 60 60 := Nat.ModEq.refl _
  have ht : Nat.totient 49 = 42 := by decide
  rw [finiteProductKernel, if_pos hm, if_pos hc, ht, Nat.cast_ofNat]

example :
    finiteProductMass (Finset.univ : Finset (Fin 2)) (fun _ => 49)
      (fun i => if i = 0 then (2 : ℂ) else -1) 49 = 1 := by
  norm_num [finiteProductMass, Fin.sum_univ_two]
