import ImbalancedChen.Part3ActualIImaginaryArgumentJRotation
import Lean

open Complex
open ImbalancedChen.Part3.ActualGeneralJBesselSourceOnly
open ImbalancedChen.Part3.ActualComplexArgumentISlit20261026b
open ImbalancedChen.Part3.ActualIImaginaryArgumentJRotation20261026b

example (t : ℝ) {q : ℝ} (hq : 0 < q) :
    complexArgumentI (2 * I * (t : ℂ)) (I * (q : ℂ)) =
      Complex.exp (I * (Real.pi : ℂ) * (2 * I * (t : ℂ)) / 2) *
        generalJ (2 * I * (t : ℂ)) q :=
  complexArgumentI_rotate_upper _ hq

example (t : ℝ) {q : ℝ} (hq : 0 < q) :
    complexArgumentI (2 * I * (t : ℂ)) ((-I) * (q : ℂ)) =
      Complex.exp ((-I) * (Real.pi : ℂ) * (2 * I * (t : ℂ)) / 2) *
        generalJ (2 * I * (t : ℂ)) q :=
  complexArgumentI_rotate_lower _ hq

#print axioms ImbalancedChen.Part3.ActualGeneralJComplexArgument20261025a.positive_mul_I_cpow
#print axioms ImbalancedChen.Part3.ActualGeneralJComplexArgument20261025a.positive_mul_neg_I_cpow
#print axioms ImbalancedChen.Part3.ActualGeneralJComplexArgument20261025a.conj_generalJComplex
#print axioms ImbalancedChen.Part3.ActualComplexArgumentISlit20261026b.complexArgumentI_analyticAt
#print axioms ImbalancedChen.Part3.ActualIImaginaryArgumentJRotation20261026b.complexArgumentI_rotate_upper
#print axioms ImbalancedChen.Part3.ActualIImaginaryArgumentJRotation20261026b.complexArgumentI_rotate_lower
#print axioms ImbalancedChen.Part3.ActualIImaginaryArgumentJRotation20261026b.deriv_complexArgumentI_rotate_upper
#print axioms ImbalancedChen.Part3.ActualIImaginaryArgumentJRotation20261026b.deriv_complexArgumentI_rotate_lower

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualGeneralJComplexArgument20261025a.positive_mul_I_cpow,
    `ImbalancedChen.Part3.ActualGeneralJComplexArgument20261025a.positive_mul_neg_I_cpow,
    `ImbalancedChen.Part3.ActualGeneralJComplexArgument20261025a.conj_generalJComplex,
    `ImbalancedChen.Part3.ActualComplexArgumentISlit20261026b.complexArgumentI_analyticAt,
    `ImbalancedChen.Part3.ActualIImaginaryArgumentJRotation20261026b.complexArgumentI_rotate_upper,
    `ImbalancedChen.Part3.ActualIImaginaryArgumentJRotation20261026b.complexArgumentI_rotate_lower,
    `ImbalancedChen.Part3.ActualIImaginaryArgumentJRotation20261026b.deriv_complexArgumentI_rotate_upper,
    `ImbalancedChen.Part3.ActualIImaginaryArgumentJRotation20261026b.deriv_complexArgumentI_rotate_lower]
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
  liftIO <| IO.FS.writeFile "original_j_i_rotation_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"ORIGINAL_J_I_ROTATION_GRAPH_WRITTEN nodes={nodes.size}"
