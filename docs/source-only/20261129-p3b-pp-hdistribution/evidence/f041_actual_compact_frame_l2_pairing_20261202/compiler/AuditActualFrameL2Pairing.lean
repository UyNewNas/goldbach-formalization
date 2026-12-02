import ImbalancedChen.Part3ActualFrameL2Fourier
import Lean

open Set MeasureTheory Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups
open ImbalancedChen.Part3.Gamma0QuotientCellPushforward20261025a
open ImbalancedChen.Part3.ActualContinuousPoincarePairing20261110
open ImbalancedChen.Part3.NormalizedCuspCompactPoincare20261026b
open ImbalancedChen.Part3.NormalizedCuspCompactFourierFubini20261026b

example (N : ℕ) [NeZero N] (one : Bool) (m : ℤ) (ψ : ℝ → ℂ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hp : tsupport ψ ⊆ Ioi (0 : ℝ))
    (U : Gamma0OrbitSpace N → ℂ) (hU : MemLp U 2 (carrierPushforward N)) :
    (∫ q, star (originalPoincare N one m ψ q) * U q ∂carrierPushforward N) =
      ∫ y in Ioi (0 : ℝ), ((y⁻¹)^2 : ℝ) •
        (star (ψ y) * frameFourier N (NeZero.pos N) (originalFrame one) U m y) := by
  rw [original_eq_framed N one m ψ hc hp]
  exact framePoincare_pairing_eq_fourier N (NeZero.pos N) (originalFrame one) m ψ hψ hc hp U hU

#print axioms ImbalancedChen.Part3.Gamma0CompactQuotientMeasureDomination20261025a.compactQuotientPushforward_le
#print axioms ImbalancedChen.Part3.Gamma0CompactQuotientLocalLp20261025a.quotient_memLp_pullback_compact
#print axioms ImbalancedChen.Part3.NormalizedCuspCompactPoincare20261026b.framePoincare_pairing_eq_strip
#print axioms ImbalancedChen.Part3.NormalizedCuspCompactPoincare20261026b.framePoincare_pairing_eq_fourier

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.Gamma0CompactQuotientMeasureDomination20261025a.compactQuotientPushforward_le,
    `ImbalancedChen.Part3.Gamma0CompactQuotientLocalLp20261025a.quotient_memLp_pullback_compact,
    `ImbalancedChen.Part3.NormalizedCuspCompactPoincare20261026b.framePoincare_pairing_eq_strip,
    `ImbalancedChen.Part3.NormalizedCuspCompactPoincare20261026b.framePoincare_pairing_eq_fourier]
  let projectName := fun n : Name =>
    match env.getModuleIdxFor? n with
    | some idx => (`ImbalancedChen).isPrefixOf env.header.moduleNames[idx]!
    | none => false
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
    let proofValueConstants := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson typeConstants),
      ("proof_value_constants", namesJson proofValueConstants),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in typeConstants ++ proofValueConstants do
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f041_actual_frame_l2_pairing_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_ACTUAL_FRAME_L2_PAIRING_DAG nodes={nodes.size}"
