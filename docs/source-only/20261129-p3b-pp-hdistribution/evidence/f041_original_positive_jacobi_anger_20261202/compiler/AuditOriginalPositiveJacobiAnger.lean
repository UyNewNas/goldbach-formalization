import ImbalancedChen.Part3OriginalPositiveJacobiAnger
import Lean

open ImbalancedChen.Part3.OriginalPositiveJacobiAnger20261112
open ImbalancedChen.Part3.ActualPositiveHolomorphicWeights20261112 (intJ)

#print axioms ImbalancedChen.Part3.OriginalPositiveJacobiAnger20261112.generating
#print axioms ImbalancedChen.Part3.OriginalPositiveJacobiAnger20261112.sin_cosh
#print axioms ImbalancedChen.Part3.OriginalPositiveJacobiAnger20261112.sin_sin

example (q : ℝ) (z : ℂ) :
    HasSum (fun j : ℕ => 2*(-1:ℂ)^j*intJ (2*j+1) q*Complex.cosh (((2*j+1:ℕ):ℂ)*z))
      (Complex.sin ((q:ℂ)*Complex.cosh z)) :=
  sin_cosh q z

example (q t : ℝ) :
    HasSum (fun j : ℕ => 2*intJ (2*j+1) q*(Real.sin (((2*j+1:ℕ):ℝ)*t):ℂ))
      (Real.sin (q*Real.sin t):ℂ) :=
  sin_sin q t

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalPositiveJacobiAnger20261112.generating,
    `ImbalancedChen.Part3.OriginalPositiveJacobiAnger20261112.sin_cosh,
    `ImbalancedChen.Part3.OriginalPositiveJacobiAnger20261112.sin_sin]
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
  liftIO <| IO.FS.writeFile "positive_jacobi_anger_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"POSITIVE_JACOBI_ANGER_GRAPH_WRITTEN nodes={nodes.size}"
