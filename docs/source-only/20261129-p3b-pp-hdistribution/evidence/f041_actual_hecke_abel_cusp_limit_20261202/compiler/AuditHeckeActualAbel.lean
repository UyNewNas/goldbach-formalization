import ImbalancedChen.Part3OriginalHeckeLimitFamily
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

open UpperHalfPlane Filter ImbalancedChen.Part3
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)
open OriginalHolomorphicPoincare20261112 OriginalHeckeCuspExpansion20261112
open OriginalHeckeLimitFamily20261112
open scoped Topology MatrixGroups UpperHalfPlane ModularForm

#print axioms OriginalHeckeLimitFamily20261112.heckeP_tendstoLocallyUniformly
#print axioms OriginalHeckeLimitFamily20261112.global_bound
#print axioms OriginalHeckeLimitFamily20261112.zero_at_cusps

example (N m : ℕ) [NeZero N] (hm : 0 < m) :
    TendstoLocallyUniformly (fun s : ℝ => heckeP N 1 m s ∣[(2 : ℤ)] cuspOneMatrix)
      (fun w => expansion N 1 m cuspOneMatrix (zeroS, w)) (𝓝[>] (0 : ℝ)) :=
  heckeP_tendstoLocallyUniformly N 1 m Nat.one_pos hm cuspOneMatrix

example (N m : ℕ) [NeZero N] (hm : 0 < m) :
    IsZeroAtImInfty (Pzero N 1 m ∣[(2 : ℤ)] cuspOneMatrix) :=
  zero_at_cusps N 1 m Nat.one_pos hm cuspOneMatrix

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalHeckeLimitFamily20261112.heckeP_tendstoLocallyUniformly,
    `ImbalancedChen.Part3.OriginalHeckeLimitFamily20261112.global_bound,
    `ImbalancedChen.Part3.OriginalHeckeLimitFamily20261112.zero_at_cusps]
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
  liftIO <| IO.FS.writeFile "hecke_actual_abel_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"HECKE_ACTUAL_ABEL_GRAPH_WRITTEN nodes={nodes.size}"
