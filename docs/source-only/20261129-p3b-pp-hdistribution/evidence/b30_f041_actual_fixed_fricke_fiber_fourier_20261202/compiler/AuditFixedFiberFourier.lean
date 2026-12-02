import ImbalancedChen.Part3InfinityZeroActualFiberFourier
import ImbalancedChen.P3BM001ActualSquareE2W4PoissonCusp
import Batteries.Tactic.OpenPrivate
import Lean

open ImbalancedChen.Part3.CompactParabolicNormalIndex20261025a
open ImbalancedChen.Part3.InfinityZeroActualFiberFourier20261026a
open ImbalancedChen.Part3.ActualCompactBruhatKernel20261025a
open ImbalancedChen.Part3.OriginalNonzeroCuspOneSource20261102
open ImbalancedChen.Part3 (MediumAtom)
open ImbalancedChen.Part3.M001
open MeasureTheory Set
open scoped FourierTransform
open private kloosterman_both_negative from ImbalancedChen.P3BM001ActualSquareE2W4PoissonCusp

#check compactCosetSeed
#check zeroFiberSeed_norm_summable
#check actualZeroFiber_fourierIntegral

#print axioms compactCosetSeed
#print axioms zeroFiberSeed_norm_summable
#print axioms actualZeroFiber_fourierIntegral

-- The original B15 sign and level, with the actual compact-probe fiber.
example (a : MediumAtom) (q : F041BetaKey) (d m : ℕ) [NeZero d]
    (hz : 0 < q.2) (negativeM : Bool) (y : ℝ) (hy : 0 < y) (ψ : ℝ → ℂ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (hposψ : tsupport ψ ⊆ Ioi (0 : ℝ)) :
    let h := if negativeM then -(a.residue * q.1) else a.residue * q.1
    (∫ x in (0 : ℝ)..1, _root_.fourier (-(m : ℤ)) (x : UnitAddCircle) *
      actualZeroFiber q.2 hz d h ψ (horizontalPoint y hy x)) =
      (if hgate : q.2.Coprime d then
        P3Period64NativeReconstructionSourceOnly.e (-(h : ℝ) / (q.2 : ℝ)) *
          cuspOneMatrixSum q.2 d hgate (m : ℤ) h
      else 0) *
        𝓕 (actualKernel (zeroModulus q.2 d) (zeroModulus_ne_zero q.2 hz d) y hy h ψ) (m : ℝ) := by
  intro h
  rw [actualZeroFiber_fourierIntegral q.2 hz d y hy h (m : ℤ) ψ hψ hcψ hposψ]
  simp only [Int.cast_natCast]
  congr 1
  split_ifs with hc
  · rw [neg_mul, kloosterman_both_negative]
    simpa only [neg_div] using physical_kloosterman_eq_cuspOne q.2 d hz hc (m : ℤ) h
  · rfl

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.CompactParabolicNormalIndex20261025a.compactCosetSeed,
    `ImbalancedChen.Part3.InfinityZeroActualFiberFourier20261026a.zeroFiberSeed_norm_summable,
    `ImbalancedChen.Part3.InfinityZeroActualFiberFourier20261026a.actualZeroFiber_fourierIntegral]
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
  liftIO <| IO.FS.writeFile "fixed_fiber_fourier_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"FIXED_FIBER_FOURIER_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
