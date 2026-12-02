import ImbalancedChen.Part3InfinityZeroActualFiberGeometricPair
import ImbalancedChen.P3BM001ActualSquareE2W4PoissonCusp
import Batteries.Tactic.OpenPrivate
import Lean

open ImbalancedChen.Part3.CompactCuspGeometricFubini20261025a
open ImbalancedChen.Part3.InfinityZeroActualFiberGeometricPair20261026a
open ImbalancedChen.Part3.OriginalNonzeroCuspOneSource20261102
open ImbalancedChen.Part3 (MediumAtom)
open ImbalancedChen.Part3.M001
open MeasureTheory Set
open private kloosterman_both_negative from ImbalancedChen.P3BM001ActualSquareE2W4PoissonCusp

-- Actual B15 orientation and pair kernel at the physical mixed cusp.
theorem auditActualB15FixedDMixedFiber
    (a : MediumAtom) (q : F041BetaKey) (d m : ℕ) [NeZero d]
    (hz : 0 < q.2) (negativeM : Bool) (ψ φ : ℝ → ℂ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (hposψ : tsupport ψ ⊆ Ioi (0 : ℝ))
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) (hposφ : tsupport φ ⊆ Ioi (0 : ℝ)) :
    let h := if negativeM then -(a.residue * q.1) else a.residue * q.1
    (∫ y : ℝ, mixedFiberPairSlice q.2 hz d (m : ℤ) h ψ φ y) =
      (if hgate : q.2.Coprime d then
        P3Period64NativeReconstructionSourceOnly.e (-(h : ℝ) / (q.2 : ℝ)) *
          cuspOneMatrixSum q.2 d hgate (m : ℤ) h
      else 0) * ∫ x : ℝ, ∫ y : ℝ, mixedOrbitKernel q.2 d (m : ℤ) h ψ φ (x, y) := by
  intro h
  rw [integrated_actualMixedFiber_eq_geometric q.2 hz d (m : ℤ) h ψ φ
    hψ hcψ hposψ hφ hcφ hposφ]
  congr 1
  split_ifs with hc
  · rw [neg_mul, kloosterman_both_negative]
    simpa only [neg_div] using physical_kloosterman_eq_cuspOne q.2 d hz hc (m : ℤ) h
  · rfl

#check mixedOrbitKernel_eq_realC
#check integrated_actualMixedFiber_eq_geometric
#check auditActualB15FixedDMixedFiber

#print axioms geometricPairKernel_integrable
#print axioms fixed_modulus_geometric_double_integral
#print axioms integrated_actualMixedFiber_eq_geometric
#print axioms auditActualB15FixedDMixedFiber

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.CompactCuspGeometricFubini20261025a.geometricPairKernel_integrable,
    `ImbalancedChen.Part3.CompactCuspGeometricFubini20261025a.fixed_modulus_geometric_double_integral,
    `ImbalancedChen.Part3.InfinityZeroActualFiberGeometricPair20261026a.integrated_actualMixedFiber_eq_geometric,
    `auditActualB15FixedDMixedFiber]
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
  liftIO <| IO.FS.writeFile "fixed_d_mixed_fubini_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"FIXED_D_MIXED_FUBINI_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
