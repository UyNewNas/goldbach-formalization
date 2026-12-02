import ImbalancedChen.Part3OriginalHeckeCuspExpansion
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

open UpperHalfPlane ImbalancedChen.Part3
open Gamma0ActualCuspsSourceOnly (cuspOneMatrix)
open OriginalHolomorphicPoincare20261112 OriginalHeckeCosetRows20261112
open OriginalHeckeRowSlash20261112 OriginalHeckePhysicalRow20261112
open OriginalHeckeCuspSeries20261112 OriginalHeckeCuspExpansion20261112
open scoped MatrixGroups UpperHalfPlane ModularForm

#print axioms OriginalHeckeCuspExpansion20261112.denominator_integer
#print axioms OriginalHeckeCuspExpansion20261112.heckeP_expansion
example (N m : ℕ) [NeZero N] (hm : 0 < m) (p : Params) (hp : 0 < p.1.val) :
    (heckeP N 1 m p.1.val ∣[(2 : ℤ)] cuspOneMatrix) p.2 =
      expansion N 1 m cuspOneMatrix p :=
  heckeP_expansion N 1 m Nat.one_pos hm cuspOneMatrix p hp

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalHeckeRowSlash20261112.heckeP_rows,
    `ImbalancedChen.Part3.OriginalHeckeRowSlash20261112.rows_norm_summable,
    `ImbalancedChen.Part3.OriginalHeckeRowSlash20261112.heckeP_row_hasSum,
    `ImbalancedChen.Part3.OriginalHeckeRowSlash20261112.heckeP_automorphic,
    `ImbalancedChen.Part3.OriginalHeckeRowSlash20261112.zero_seed,
    `ImbalancedChen.Part3.OriginalHeckePhysicalRow20261112.physical_row,
    `ImbalancedChen.Part3.OriginalHeckePhysicalRow20261112.term_lift,
    `ImbalancedChen.Part3.OriginalHeckeCuspExpansion20261112.denominator_integer,
    `ImbalancedChen.Part3.OriginalHeckeCuspExpansion20261112.heckeP_expansion]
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
  liftIO <| IO.FS.writeFile "hecke_original_expansion_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"HECKE_ORIGINAL_EXPANSION_GRAPH_WRITTEN nodes={nodes.size}"
