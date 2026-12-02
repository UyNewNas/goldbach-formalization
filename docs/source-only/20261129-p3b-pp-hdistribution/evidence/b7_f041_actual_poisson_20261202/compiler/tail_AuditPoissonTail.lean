import ImbalancedChen.P3BM001ActualSquareE2W4PoissonTail
import Lean

open ImbalancedChen.Part3.M001

#check f041CommonPoissonCutoff
#check f041RetainedPoissonFrequency
#check f041BetaKernelCommonPoisson
#check f041BetaKernelPoissonTail
#check f041_mem_retainedPoissonFrequency
#check f041BetaKernel_eq_commonPoisson_add_tail
#check f041W4SmoothBlock_eq_diagonal_add_commonPoisson_add_tail
#check f041BetaKernelPoissonTail_norm_le

#print axioms f041_mem_retainedPoissonFrequency
#print axioms f041BetaKernel_eq_commonPoisson_add_tail
#print axioms f041W4SmoothBlock_eq_diagonal_add_commonPoisson_add_tail
#print axioms f041BetaKernelPoissonTail_norm_le

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.M001.f041_mem_retainedPoissonFrequency,
    `ImbalancedChen.Part3.M001.f041BetaKernel_eq_commonPoisson_add_tail,
    `ImbalancedChen.Part3.M001.f041W4SmoothBlock_eq_diagonal_add_commonPoisson_add_tail,
    `ImbalancedChen.Part3.M001.f041BetaKernelPoissonTail_norm_le]
  let projectName := fun n : Name =>
    (`ImbalancedChen).isPrefixOf n || n.toString.startsWith "_private.ImbalancedChen."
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
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson ts),
      ("proof_value_constants", namesJson vs),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in ts ++ vs do
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [
    ("roots", namesJson roots),
    ("scope", Json.str "Project declarations recursively expanded with separate type and proof-value edges. Other declarations are recorded as boundary leaves. Imported mathematical suppliers are reused from B@c95a146 and its accepted dependencies."),
    ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "tail_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"TAIL_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
