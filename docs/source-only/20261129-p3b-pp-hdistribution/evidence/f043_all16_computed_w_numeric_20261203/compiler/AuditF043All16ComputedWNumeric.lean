import ImbalancedChen.P3BAll16ComputedWNumeric
import Lean

#print axioms ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.actual_computed_W_beta_monomials
#print axioms ImbalancedChen.P5Z.ActualComputedWLocalScale.exists_actual_HB_W_dyadic_threshold

open ImbalancedChen.Part3 ImbalancedChen.P5Z.U1011OriginalFifteenMediumNumericGates

/-- Check the exact moving-residue and exponent normalization of the
four size fields in the Medium receiver. -/
example (d : MediumAtom) (N : ℕ) (s : ℝ) (hr : d.residue = (N : ℤ))
    (hg : NumericGates N d.scale d.U d.Q1 d.Q2 d.Q3 s) :
    d.Q1 < d.U * d.scale ^ (-s) ∧
    d.U ^ 2 * d.Q2 * d.Q3 ^ 2 < d.scale ^ (1 - 8 * s) ∧
    (d.residue.natAbs : ℝ) ^ (7 / 32 : ℝ) * d.U * d.Q1 * d.Q2 ^ 5 * d.Q3 ^ 2 <
      d.scale ^ (2 - 15 * s) ∧
    d.U ^ (1 + 2 * (7 / 32 : ℝ)) * d.Q1 *
        d.Q2 ^ (5 - 2 * (7 / 32 : ℝ)) * d.Q3 ^ (2 + 2 * (7 / 32 : ℝ)) <
      d.scale ^ (2 - 15 * s) := by
  rw [hr]
  norm_num [NumericGates] at hg ⊢
  exact hg

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.P5Z.All16ComputedWholeWordAssignment.actual_computed_W_beta_monomials, `ImbalancedChen.P5Z.ActualComputedWLocalScale.exists_actual_HB_W_dyadic_threshold]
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
  liftIO <| IO.FS.writeFile "f043_all16_computed_w_numeric_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_ALL16_COMPUTED_W_NUMERIC_GRAPH_WRITTEN nodes={nodes.size}"

