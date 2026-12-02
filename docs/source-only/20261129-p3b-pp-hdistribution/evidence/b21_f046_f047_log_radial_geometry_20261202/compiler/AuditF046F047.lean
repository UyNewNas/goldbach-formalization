import ImbalancedChen.P4BBadPairLogRadialGeometry
import Lean

example {b : ℝ} {r q : ℕ} (hb : 0 < b) (hr : r.Prime) (hq : q.Prime)
    (hbad : (q : ℝ) ^ b < (r : ℝ)) (ho : r ≤ q) :
    ((r * q : ℕ) : ℝ) ^ (b / (1 + b)) < (r : ℝ) ∧
      ((r * q : ℕ) : ℝ) ^ (b / (1 + b)) < (q : ℝ) :=
  ImbalancedChen.prime_halfProduct_rpow_lt_factors hb
    (Nat.cast_pos.mpr (Nat.mul_pos hr.pos hq.pos)) hr hq hbad ho le_rfl

#print axioms ImbalancedChen.halfProduct_exponent_pos_lt_half
#print axioms ImbalancedChen.halfProduct_rpow_lt_left
#print axioms ImbalancedChen.prime_halfProduct_rpow_lt_factors
#print axioms ImbalancedChen.realHalfProductSource_prime_divisor_rough
#print axioms ImbalancedChen.strict_realHalfProductPairs_iff_logRadial
#print axioms ImbalancedChen.eventually_strict_realHalfProductPairs_logRadial_sandwich

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.halfProduct_exponent_pos_lt_half,
    `ImbalancedChen.halfProduct_rpow_lt_left,
    `ImbalancedChen.prime_halfProduct_rpow_lt_factors,
    `ImbalancedChen.realHalfProductSource_prime_divisor_rough,
    `ImbalancedChen.strict_realHalfProductPairs_iff_logRadial,
    `ImbalancedChen.eventually_strict_realHalfProductPairs_logRadial_sandwich]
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
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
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
    ("scope", Json.str "Project declarations recursively expanded with separate type and proof-value edges; external declarations remain recorded boundary leaves. Kernel replay covers the new modules; imported suppliers retain their prior receipts."),
    ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f046_f047_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F046_F047_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
