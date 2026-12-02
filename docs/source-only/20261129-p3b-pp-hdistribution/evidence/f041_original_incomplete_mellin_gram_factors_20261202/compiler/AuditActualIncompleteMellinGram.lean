import ImbalancedChen.Part3ActualIncompleteGramIntegrand
import ImbalancedChen.Part3ActualIncompleteMellinFactors
import Lean

#print axioms ImbalancedChen.Part3.ActualIncompleteEisensteinGram20261110.gramIntegrand
#print axioms ImbalancedChen.Part3.ActualIncompleteMellinFactors20261110.heightMellin_entire
#print axioms ImbalancedChen.Part3.ActualIncompleteMellinFactors20261110.moment_entire

namespace ImbalancedChen.Part3
open Set MeasureTheory
open ActualInfinityCuspAnnihilator20261026b SmoothZeroHeightSeedProfiles20261026b
open ActualIncompleteEisensteinTransform20261110 ActualIncompleteMellinFactors20261110
open NativeCuspCompactMellinSynthesis20261027 CompactHeightMellinInversion20261027

example (ψ : HeightSeed) (s : ℂ) :
    moment ψ s = ∫ y in Ioi (0 : ℝ), ((y⁻¹)^2 : ℝ) • (star (ψ.toFun y) * (y : ℂ)^s) := rfl

example (ψ : SmoothHeightSeed) (σ t : ℝ) :
    heightMellin ψ.toHeightSeed (verticalParameter σ t) = mellinAngular ψ σ t :=
  heightMellin_angular ψ σ t

end ImbalancedChen.Part3

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualIncompleteEisensteinGram20261110.gramIntegrand,
    `ImbalancedChen.Part3.ActualIncompleteMellinFactors20261110.heightMellin_entire,
    `ImbalancedChen.Part3.ActualIncompleteMellinFactors20261110.moment_entire]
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
  liftIO <| IO.FS.writeFile "incomplete_mellin_gram_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"INCOMPLETE_MELLIN_GRAM_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
