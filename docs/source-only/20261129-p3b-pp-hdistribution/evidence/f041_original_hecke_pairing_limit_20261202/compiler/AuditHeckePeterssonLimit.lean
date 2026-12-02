import ImbalancedChen.Part3OriginalHolomorphicPoincare
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

open Filter Set
open scoped Topology
open ImbalancedChen.Part3
open scoped OriginalHolomorphicPeterssonSpace20261112
open OriginalPeterssonPretrace20261112
open OriginalHolomorphicPoincare20261112

#print axioms density_sum
#print axioms hecke_pairing
#print axioms holComponent_eq
#print axioms heckeMass_at_zero
#print axioms holComponent_limit

example (N : ℕ) [NeZero N] {m : ℕ} (hm : 0 < m) :
    Tendsto (holComponent N 1 m) (𝓝[>] (0 : ℝ)) (𝓝 (Pvector N 1 1 m)) :=
  holComponent_limit N 1 Nat.one_pos hm

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalHolomorphicPoincare20261112.density_sum,
    `ImbalancedChen.Part3.OriginalHolomorphicPoincare20261112.hecke_pairing,
    `ImbalancedChen.Part3.OriginalHolomorphicPoincare20261112.holComponent_eq,
    `ImbalancedChen.Part3.OriginalHolomorphicPoincare20261112.heckeMass_at_zero,
    `ImbalancedChen.Part3.OriginalHolomorphicPoincare20261112.holComponent_limit]
  let tracked (n : Name) :=
    (env.getModuleIdxFor? n).any fun i =>
      (`ImbalancedChen).isPrefixOf env.header.moduleNames[i]!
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
  liftIO <| IO.FS.writeFile "hecke_limit_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"HECKE_LIMIT_GRAPH_WRITTEN nodes={nodes.size}"
