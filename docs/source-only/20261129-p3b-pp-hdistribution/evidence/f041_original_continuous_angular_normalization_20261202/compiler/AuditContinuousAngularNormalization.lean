import ImbalancedChen.Part3AngularFourierSchwartz
import Lean

open MeasureTheory
open scoped SchwartzMap
open ImbalancedChen.Part3.AngularFourierUnitary20261026b
open ImbalancedChen.Part3.HeightMellinUnitary20261026b

example (f g : 𝓢(ℝ, ℂ)) :
    (1 / 2 : ℂ) * inner ℂ (angularFourierUnitary (f.toLp 2)) (angularFourierUnitary (g.toLp 2)) =
      ((4 * Real.pi)⁻¹ : ℝ) • (∫ t, star (angularTransform f t) * angularTransform g t) := by
  have hPair : inner ℂ (angularFourierUnitary (f.toLp 2)) (angularFourierUnitary (g.toLp 2)) =
      ∫ t, star (angularTransform f t) * angularTransform g t ∂angularMeasure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [angularFourierUnitary_schwartz_ae f, angularFourierUnitary_schwartz_ae g] with t hf hg
    simp only [RCLike.inner_apply', ← Complex.star_def, hf, hg]
  rw [hPair, angularMeasure_integral]
  simp only [Complex.real_smul]
  have hc : (1 / 2 : ℂ) * ↑((2 * Real.pi)⁻¹) = ↑((4 * Real.pi)⁻¹) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  rw [← mul_assoc, hc]

#print axioms ImbalancedChen.Part3.AngularFourierUnitary20261026b.angularMeasure_integral
#print axioms ImbalancedChen.Part3.AngularFourierUnitary20261026b.angularFourierUnitary
#print axioms ImbalancedChen.Part3.HeightMellinUnitary20261026b.angularInverse_angularTransform_schwartz
#print axioms ImbalancedChen.Part3.HeightMellinUnitary20261026b.angularFourierUnitary_schwartz_ae

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.AngularFourierUnitary20261026b.angularMeasure_integral,
    `ImbalancedChen.Part3.AngularFourierUnitary20261026b.angularFourierUnitary,
    `ImbalancedChen.Part3.HeightMellinUnitary20261026b.angularInverse_angularTransform_schwartz,
    `ImbalancedChen.Part3.HeightMellinUnitary20261026b.angularFourierUnitary_schwartz_ae]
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
  liftIO <| IO.FS.writeFile "continuous_angular_normalization_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"CONTINUOUS_ANGULAR_NORMALIZATION_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
