import ImbalancedChen.Part3NativeCuspScatteringDirichlet
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

#print axioms ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringWidthFactor
#print axioms ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletCoeff
#print axioms ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringCoeffComplex
#print axioms ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletTerm
#print axioms ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletSeries
#print axioms ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletSeries_eq_tsum
#print axioms ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletCoeff_zero
#print axioms ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletTerm_eq_weighted_card
#print axioms ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletTerm_norm_le
#print axioms ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletTerm_norm_summable

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringWidthFactor,
    `ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletCoeff,
    `ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringCoeffComplex,
    `ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletTerm,
    `ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletSeries,
    `ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletSeries_eq_tsum,
    `ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletCoeff_zero,
    `ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletTerm_eq_weighted_card,
    `ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletTerm_norm_le,
    `ImbalancedChen.Part3.NativeCuspScatteringDirichlet20261027.scatteringDirichletTerm_norm_summable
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
  liftIO <| IO.FS.writeFile "native_scattering_dirichlet_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"NATIVE_SCATTERING_DIRICHLET_GRAPH_WRITTEN nodes={nodes.size}"
