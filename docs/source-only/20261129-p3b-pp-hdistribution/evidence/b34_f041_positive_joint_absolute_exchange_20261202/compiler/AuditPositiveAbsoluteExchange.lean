import ImbalancedChen.Part3OriginalHolomorphicProjectionPrices
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

open ImbalancedChen.Part3
open OriginalHolomorphicProjectionPrices20261112
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)

#check @joint_absolute
#print axioms joint_absolute

example (N m : ℕ) [NeZero N] (hm : 0 < m) (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    Summable (fun p : ℕ+ × ℕ => ‖joint N m 0 (spectralTest ell Y) p‖) :=
  joint_absolute N m 0 hm ell hY

example (N m h : ℕ) [NeZero N] (hm : 0 < m) (ell : D4 → ℤ) {Y : ℝ} (hY : 0 < Y) :
    (∑' d : ℕ+, ∑' j : ℕ, joint N m h (spectralTest ell Y) (d,j)) =
      ∑' j : ℕ, ∑' d : ℕ+, joint N m h (spectralTest ell Y) (d,j) := by
  let row (d : ℕ+) (j : ℕ) := joint N m h (spectralTest ell Y) (d,j)
  have hs : Summable (Function.uncurry row) := (joint_absolute N m h hm ell hY).of_norm
  exact (Summable.tsum_comm (f := row) hs).symm

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.OriginalHolomorphicProjectionPrices20261112.joint_absolute]
  let tracked (n : Name) :=
    (env.getModuleIdxFor? n).any fun i =>
      let ownerModule := env.header.moduleNames[i]!
      (`ImbalancedChen).isPrefixOf ownerModule || (`MathlibNt).isPrefixOf ownerModule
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
  liftIO <| IO.FS.writeFile "positive_exchange_declaration_graph.json" <|
    (Json.mkObj [("roots", nameList roots), ("nodes", Json.arr nodes)]).pretty ++ "\n"
  logInfo m!"POSITIVE_EXCHANGE_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
