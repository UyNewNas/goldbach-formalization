import ImbalancedChen.P3BOriginalFull87CoprimeMeanCorrection
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option pp.proofs false

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name :=
    #[`ImbalancedChen.P3BActualCoprimeMeanCorrection.eventually_original_full87_coprime_correction]
  let projectName := fun n : Name =>
    (`ImbalancedChen).isPrefixOf n ||
      (env.getModuleIdxFor? n).any fun idx =>
        (`ImbalancedChen).isPrefixOf env.header.moduleNames[idx]!
  let namesJson := fun ns : Array Name => Json.arr (ns.map (fun n => Json.str n.toString))
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  let mut indexRoots : Array Json := #[]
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
    if moduleName == `ImbalancedChen.P1HistoricalFifthIndexBridge ||
        moduleName == `ImbalancedChen.P1HistoricalFifthTypedArchiveShape then
      indexRoots := indexRoots.push (Json.mkObj [
        ("name", Json.str n.toString),
        ("type", Json.str (reprStr ci.type)),
        ("value", Json.str (reprStr (ci.value? true))),
        ("type_constants", namesJson ts),
        ("value_constants", namesJson vs)])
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
    ("scope", Json.str "Project declarations classified by actual declaring module or ImbalancedChen namespace; separate type and proof-value edges; external declarations remain boundary leaves."),
    ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "full_module_aware_graph.json" (payload.pretty ++ "\n")
  liftIO <| IO.FS.writeFile "index_reached_exact.json" ((Json.arr indexRoots).compress ++ "\n")
  logInfo m!"F044_MODULE_AWARE_GRAPH_WRITTEN nodes={nodes.size} index={indexRoots.size}"
