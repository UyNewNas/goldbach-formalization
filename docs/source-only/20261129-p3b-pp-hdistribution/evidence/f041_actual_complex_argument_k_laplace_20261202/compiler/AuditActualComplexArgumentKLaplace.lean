import ImbalancedChen.Part3ActualComplexArgumentKHolomorphic
import Lean

open Set MeasureTheory
open ImbalancedChen.Part3.ActualComplexArgumentKLaplace20261026b
open ImbalancedChen.Part3.ActualComplexArgumentKHolomorphic20261026b
open ComplexOrderKBridgeSourceOnly

example (ν : ℂ) (q : ℝ) :
    complexArgumentK ν (q : ℂ) = complexOrderK ν q :=
  complexArgumentK_real ν q

example (ν : ℂ) {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    AnalyticAt ℂ (complexArgumentK ν) ((ε : ℂ) + Complex.I * (q : ℂ)) := by
  apply complexArgumentK_analyticOnNhd ν
  simpa [rightHalfPlane, Complex.mul_re] using hε

#print axioms ImbalancedChen.Part3.ActualComplexArgumentKLaplace20261026b.complexArgumentK_eq_integral
#print axioms ImbalancedChen.Part3.ActualComplexArgumentKLaplace20261026b.complexArgumentK_real
#print axioms ImbalancedChen.Part3.ActualComplexArgumentKLaplace20261026b.argumentMoment_integrable
#print axioms ImbalancedChen.Part3.ActualComplexArgumentKHolomorphic20261026b.complexArgumentK_analyticOnNhd
#print axioms ImbalancedChen.Part3.ActualComplexArgumentKHolomorphic20261026b.complexArgumentK_derivative_integral

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualComplexArgumentKLaplace20261026b.complexArgumentK_eq_integral,
    `ImbalancedChen.Part3.ActualComplexArgumentKLaplace20261026b.complexArgumentK_real,
    `ImbalancedChen.Part3.ActualComplexArgumentKLaplace20261026b.argumentMoment_integrable,
    `ImbalancedChen.Part3.ActualComplexArgumentKHolomorphic20261026b.complexArgumentK_analyticOnNhd,
    `ImbalancedChen.Part3.ActualComplexArgumentKHolomorphic20261026b.complexArgumentK_derivative_integral]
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
  liftIO <| IO.FS.writeFile "actual_complex_argument_k_laplace_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ACTUAL_COMPLEX_ARGUMENT_K_LAPLACE_GRAPH_WRITTEN nodes={nodes.size}"
