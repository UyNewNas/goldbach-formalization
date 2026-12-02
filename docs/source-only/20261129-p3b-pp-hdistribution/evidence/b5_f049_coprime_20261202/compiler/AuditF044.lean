import ImbalancedChen.P3BActualCoprimeMeanCorrectionTerminal
import Lean

/- Verification only: source hypotheses remain exactly the printed theorem type. -/
set_option maxHeartbeats 4000000
set_option pp.proofs false

#check @ImbalancedChen.P3BActualCoprimeMeanCorrection.actual_compact_prime_product_coprime_correction_le
#check @ImbalancedChen.P3BActualCoprimeMeanCorrection.eventually_actual_compact_coprime_correction_le_singularNormalization
#print axioms ImbalancedChen.P3BActualCoprimeMeanCorrection.prime_divisor_signed_totient_sum_le
#print axioms ImbalancedChen.P3BActualCoprimeMeanCorrection.actual_compact_prime_product_coprime_correction_le
#print axioms ImbalancedChen.P3BActualCoprimeMeanCorrection.eventually_actual_compact_coprime_correction_le_singularNormalization
#print axioms ImbalancedChen.eventually_powerLog_le_singularNormalization

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P3BActualCoprimeMeanCorrection.actual_compact_prime_product_coprime_correction_le,
    `ImbalancedChen.P3BActualCoprimeMeanCorrection.eventually_actual_compact_coprime_correction_le_singularNormalization]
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
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("type_constants", namesJson ts),
      ("proof_value_constants", namesJson vs),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in ts ++ vs do
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [
    ("roots", namesJson roots),
    ("scope", Json.str "Project declarations recursively expanded through separate type and proof-value edges; imported external declarations are recorded boundary leaves."),
    ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f044_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F044_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
