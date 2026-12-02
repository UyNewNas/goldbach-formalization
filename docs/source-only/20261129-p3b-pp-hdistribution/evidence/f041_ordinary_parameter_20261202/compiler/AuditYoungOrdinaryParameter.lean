import ImbalancedChen.Part3ActualYoungOrdinaryParameter
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

#print axioms ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110.reciprocalL_differentiableAt
#print axioms ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110.primitiveFamily_differentiableAt
#print axioms ImbalancedChen.Part3.ActualYoungCriticalD20261110.ordinary_differentiable

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110.reciprocalL_differentiableAt,
    `ImbalancedChen.Part3.ActualCharacterCriticalFamily20261110.primitiveFamily_differentiableAt,
    `ImbalancedChen.Part3.ActualYoungCriticalD20261110.ordinary_differentiable
  ]
  let tracked (n : Name) :=
    (env.getModuleIdxFor? n).any fun i =>
      ((`ImbalancedChen).isPrefixOf env.header.moduleNames[i]! ||
       (`MathlibNt).isPrefixOf env.header.moduleNames[i]!)
  let nameList := fun (ns : Array Name) => Json.arr (ns.map (fun n => Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing declaration {n}"
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let owner := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i]!) |>.getD env.header.mainModule
    nodes := nodes.push (Json.mkObj [("name", Json.str n.toString),
      ("module", Json.str owner.toString), ("type_constants", nameList ts),
      ("proof_value_constants", nameList vs)])
    for dep in ts ++ vs do
      if tracked dep && !seen.contains dep then pending := pending.push dep
  liftIO <| IO.FS.writeFile "YoungOrdinaryParameter_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"YoungOrdinaryParameter_GRAPH_WRITTEN nodes={nodes.size}"
