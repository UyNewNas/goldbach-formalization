import ImbalancedChen.Part3ActualCharacterPoissonRows
import Lean

#print axioms ImbalancedChen.Part3.ActualCharacterPoissonRows20261110.positive_block_periodization
#print axioms ImbalancedChen.Part3.ActualCharacterPoissonRows20261110.positive_blockFourier

open ImbalancedChen.Part3.ActualCharacterPoissonRows20261110
open ImbalancedChen.Part3.NativeCuspComplexPowerFourier20261027

example (c q : ℕ) [NeZero c] [NeZero q] (hq : 0 < q) (hq1 : q ≠ 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (s : ℂ) (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) : blockFourier hq χ c s y hy 0 = 0 := by
  rw [positive_blockFourier c q hq χ hχ s hs y hy]
  simp [χ.map_zero' hq1]

example (c q : ℕ) [NeZero c] [NeZero q] (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (s : ℂ) (hs : 1 < s.re)
    (y : ℝ) (hy : 0 < y) (n : ℤ) (hn : n ≠ 0) (hd : (c : ℤ) ∣ n) :
    blockFourier hq χ c s y hy n = χ (c : ZMod q) * rowScale c q s *
      ((c : ℂ) * star (χ ((n / (c : ℤ) : ℤ) : ZMod q)) * gauss χ) *
      nonzeroKExpression y n s := by
  rw [positive_blockFourier c q hq χ hχ s hs y hy, if_pos hd,
    actualPowerFourier_nonzero hy hn s hs]

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualCharacterPoissonRows20261110.positive_block_periodization,
    `ImbalancedChen.Part3.ActualCharacterPoissonRows20261110.positive_blockFourier]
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
    let valueConstants := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson typeConstants),
      ("proof_value_constants", namesJson valueConstants),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in typeConstants ++ valueConstants do
      let supplierModule := (env.getModuleIdxFor? d).map (fun idx => env.header.moduleNames[idx]!)
      if supplierModule.any (fun m => (`ImbalancedChen).isPrefixOf m) && !seen.contains d then
        pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "character_positive_rows_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"CHARACTER_POSITIVE_ROWS_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
