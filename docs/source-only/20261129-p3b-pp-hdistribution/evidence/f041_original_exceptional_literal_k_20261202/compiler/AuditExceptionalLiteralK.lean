import ImbalancedChen.Part3ActualExceptionalLiteralTransform
import Lean

#print axioms ImbalancedChen.Part3.ActualKAbelSmallArgumentBound20261026b.actual_normalized_K_small_argument_bound
#print axioms ImbalancedChen.Part3.ActualExceptionalLiteralK20261202.literalK_small_argument
#print axioms ImbalancedChen.Part3.ActualExceptionalLiteralK20261202.literalK_large_argument
#print axioms ImbalancedChen.Part3.ActualExceptionalLiteralK20261202.literalK_global_budget
#print axioms ImbalancedChen.Part3.ActualExceptionalLiteralTransform20261202.literal_exceptional_transform_le_region
#print axioms ImbalancedChen.Part3.ActualExceptionalLiteralTransform20261202.literal_exceptional_transform_le_power

namespace ImbalancedChen.Part3
open ActualExceptionalLiteralTransform20261202 ActualExceptionalLiteralK20261202
open ActualOppositeBesselTransform20261112
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)

example (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    ‖kTransform 0 (spectralTest ell Y)‖ ≤ transformBudget Y := by
  have H := literal_exceptional_transform_le_power ell hY (alpha := 0)
    (by norm_num [theta])
  simpa using H

example (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    ‖kTransform ((theta : ℂ) / 2) (spectralTest ell Y)‖ ≤ transformBudget Y * (1 + 1 / Y) ^ theta := by
  have ht : 0 ≤ theta := by norm_num [theta]
  simpa only [abs_of_nonneg ht] using
    literal_exceptional_transform_le_power ell hY (alpha := theta) (by rw [abs_of_nonneg ht])
end ImbalancedChen.Part3

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualKAbelSmallArgumentBound20261026b.actual_normalized_K_small_argument_bound,
    `ImbalancedChen.Part3.ActualExceptionalLiteralK20261202.literalK_small_argument,
    `ImbalancedChen.Part3.ActualExceptionalLiteralK20261202.literalK_large_argument,
    `ImbalancedChen.Part3.ActualExceptionalLiteralK20261202.literalK_global_budget,
    `ImbalancedChen.Part3.ActualExceptionalLiteralTransform20261202.literal_exceptional_transform_le_region,
    `ImbalancedChen.Part3.ActualExceptionalLiteralTransform20261202.literal_exceptional_transform_le_power]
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
  liftIO <| IO.FS.writeFile "f041_exceptional_literal_k_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_EXCEPTIONAL_LITERAL_K_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
