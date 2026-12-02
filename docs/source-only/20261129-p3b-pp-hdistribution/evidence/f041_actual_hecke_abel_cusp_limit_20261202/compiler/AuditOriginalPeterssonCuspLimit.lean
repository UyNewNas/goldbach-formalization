import ImbalancedChen.Part3OriginalPeterssonCuspLimit
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

open ImbalancedChen.Part3
open OriginalPeterssonCuspLimit20261112 OriginalPeterssonPretrace20261112
open scoped OriginalHolomorphicPeterssonSpace20261112 MatrixGroups UpperHalfPlane

#print axioms OriginalPeterssonCuspLimit20261112.cuspLimit_eq_Pvector

example (N m : ℕ) [NeZero N] (hm : 0 < m) :
    cuspLimit N 1 m Nat.one_pos hm = Pvector N 1 1 m :=
  cuspLimit_eq_Pvector N 1 m Nat.one_pos hm

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.OriginalPeterssonCuspLimit20261112.cuspLimit_eq_Pvector]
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
  liftIO <| IO.FS.writeFile "hecke_cusp_limit_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"HECKE_CUSP_LIMIT_GRAPH_WRITTEN nodes={nodes.size}"
