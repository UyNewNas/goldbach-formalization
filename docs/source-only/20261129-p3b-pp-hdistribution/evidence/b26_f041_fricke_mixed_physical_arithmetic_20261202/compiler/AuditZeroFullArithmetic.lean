import ImbalancedChen.Part3InfinityZeroPhysicalKloosterman
import ImbalancedChen.P3BM001ActualSquareE2W4FrickeFourier
import Batteries.Tactic.OpenPrivate
import Lean

open ImbalancedChen.Part3.InfinityZeroArithmetic20261025a
open ImbalancedChen.Part3.InfinityZeroPhysicalKloosterman20261025a
open ImbalancedChen.Part3 (MediumAtom)
open ImbalancedChen.Part3.M001
open ImbalancedChen.Part3.FrickeNormalizer
open ImbalancedChen.Part3.OriginalSmoothPoissonTail
open ImbalancedChen.Part3.OriginalNonzeroCuspOneSource20261102
open scoped BigOperators
open private kloosterman_both_negative from ImbalancedChen.P3BM001ActualSquareE2W4PoissonCusp

example (N : ℕ) (hN : 0 < N) : zeroSL N hN = frickeSL N hN := rfl

-- Actual B15 orientation: the first zero-cusp phase input is h, the
-- second is the common positive mark m in the mirror mixed pairing.
example (a : MediumAtom) (q : F041BetaKey) (d m : ℕ) [NeZero d]
    (hz : 0 < q.2) (negativeM : Bool) :
    let h := if negativeM then -(a.residue * q.1) else a.residue * q.1
    (∑ r : ZeroResidue q.2 d, zeroNormalizedPhase q.2 hz d h (m : ℤ) r) =
      if hgate : q.2.Coprime d then
        P3Period64NativeReconstructionSourceOnly.e (-(h : ℝ) / (q.2 : ℝ)) *
          cuspOneMatrixSum q.2 d hgate (m : ℤ) h
      else 0 := by
  intro h
  rw [sum_zeroNormalizedPhase_eq_physical]
  split_ifs with hc
  · rw [neg_mul, kloosterman_both_negative]
    simpa only [neg_div] using physical_kloosterman_eq_cuspOne q.2 d hz hc (m : ℤ) h
  · rfl

#check zeroNormalizedPhase_eq_matrixPhase
#check zeroGeneralized_eq_physical_or_zero
#check sum_zeroNormalizedPhase_eq_physical

#print axioms zeroNormalizedPhase_eq_matrixPhase
#print axioms zeroGeneralized_eq_physical_or_zero
#print axioms sum_zeroNormalizedPhase_eq_physical

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.InfinityZeroArithmetic20261025a.zeroNormalizedPhase_eq_matrixPhase,
    `ImbalancedChen.Part3.InfinityZeroPhysicalKloosterman20261025a.zeroGeneralized_eq_physical_or_zero,
    `ImbalancedChen.Part3.InfinityZeroPhysicalKloosterman20261025a.sum_zeroNormalizedPhase_eq_physical]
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
  let payload := Json.mkObj [
    ("roots", namesJson roots),
    ("scope", Json.str "Recursively includes declarations whose actual declaring module is ImbalancedChen. External constants remain boundary leaves."),
    ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "zero_full_arithmetic_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"ZERO_FULL_ARITHMETIC_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
