import ImbalancedChen.Part3ActualCutPlaneKArgumentAnalyticity
import Lean

open Complex
open ImbalancedChen.Part3.ActualCutPlaneKOrderZeroRemovable20261026b

example {ν : ℂ} (hL : -1 < ν.re) (hU : ν.re < 1) (e : ℝ) {q : ℝ} (hq : 0 < q) :
    ContinuousAt (cutPlaneKWithZero ν) ((e : ℂ) + I * (q : ℂ)) := by
  have hslit : ((e : ℂ) + I * (q : ℂ)) ∈ Complex.slitPlane := by
    right
    simpa [Complex.mul_im] using hq.ne'
  exact (cutPlaneKWithZero_analyticOnNhd hL hU _ hslit).continuousAt

example {ν : ℂ} (hL : -1 < ν.re) (hU : ν.re < 1) (e : ℝ) {q : ℝ} (hq : 0 < q) :
    ContinuousAt (cutPlaneKWithZero ν) ((e : ℂ) - I * (q : ℂ)) := by
  have hslit : ((e : ℂ) - I * (q : ℂ)) ∈ Complex.slitPlane := by
    right
    simpa [Complex.mul_im] using hq.ne'
  exact (cutPlaneKWithZero_analyticOnNhd hL hU _ hslit).continuousAt

#print axioms ImbalancedChen.Part3.ActualICoreZeroOrderDerivative20261026b.coreOrderDerivativeZero_hasSum
#print axioms ImbalancedChen.Part3.ActualICoreZeroOrderDerivative20261026b.coreOrderDerivativeZero_analyticAt
#print axioms ImbalancedChen.Part3.ActualCutPlaneKZeroModel20261026b.complexArgumentI_order_zero_hasDerivAt
#print axioms ImbalancedChen.Part3.ActualCutPlaneKZeroModel20261026b.cutPlaneKZero_analyticOnNhd
#print axioms ImbalancedChen.Part3.ActualCutPlaneKOrderZeroRemovable20261026b.cutPlaneKWithZero_analyticOnNhd

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualICoreZeroOrderDerivative20261026b.coreOrderDerivativeZero_hasSum,
    `ImbalancedChen.Part3.ActualICoreZeroOrderDerivative20261026b.coreOrderDerivativeZero_analyticAt,
    `ImbalancedChen.Part3.ActualCutPlaneKZeroModel20261026b.complexArgumentI_order_zero_hasDerivAt,
    `ImbalancedChen.Part3.ActualCutPlaneKZeroModel20261026b.cutPlaneKZero_analyticOnNhd,
    `ImbalancedChen.Part3.ActualCutPlaneKOrderZeroRemovable20261026b.cutPlaneKWithZero_analyticOnNhd]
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
  liftIO <| IO.FS.writeFile "original_cut_plane_argument_analytic_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ORIGINAL_CUT_PLANE_ARGUMENT_ANALYTIC_GRAPH_WRITTEN nodes={nodes.size}"
