import ImbalancedChen.Part3ActualPositiveHolomorphicDiagonal
import ImbalancedChen.P3BM001ActualCuspTestBudget
import Lean

open ImbalancedChen.Part3.ActualPositiveHolomorphicWeights20261112
open ImbalancedChen.Part3.ActualPositiveHolomorphicDiagonal20261112
open ImbalancedChen.Part3.OriginalFullModulusTestJets20261102
open ImbalancedChen.Part3 (MediumAtom)
open ImbalancedChen.Part3.M001
open ImbalancedChen.Part3.ActualPoissonNormalizedFSourceOnly (spectralScale)
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)

#check spectralTest_tsupport_strict
#check spectralTest_div_q_integrable
#check moment_factorial
#check intJ_three_term
#check positive_holomorphic_diagonal
#check f041ActualBeta_signedPoissonBlock_hasSum_fullCusp
#check f041ActualCuspTests_admissible_and_budget

-- The actual B15 signed mark and the original level-one Petersson gate.
example (a : MediumAtom) (q : F041BetaKey) (p : F041W4Block) (j m : ℕ) (negativeM : Bool)
    (ell : D4 → ℤ) (Y Z : ℝ)
    (hY₀ : 0 < spectralScale (a.residue.natAbs : ℝ) ((2 : ℝ)^j) Y Z ((2 : ℝ)^p.2.1)) :
    let h := if negativeM then -(a.residue * q.1) else a.residue * q.1
    let χ : ℂ := if q.2 = 1 ∧ (m : ℤ) = h then 1 else 0
    let Φ := spectralTest ell (spectralScale (a.residue.natAbs : ℝ) ((2 : ℝ)^j) Y Z ((2 : ℝ)^p.2.1))
    HasSum (fun r : ℕ => (((2*r+1 : ℕ) : ℂ) * holWeight r Φ / (4 * (Real.pi : ℂ))) * χ)
      (-χ * diagonalMoment 0 Φ / (2 * (Real.pi : ℂ))) := by
  intro h χ Φ
  have H := ((positive_holomorphic_diagonal ell hY₀).div_const (4 * (Real.pi : ℂ))).mul_right χ
  have e : (-2 * diagonalMoment 0 Φ / (4 * (Real.pi : ℂ))) * χ =
      -χ * diagonalMoment 0 Φ / (2 * (Real.pi : ℂ)) := by
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    <;> ring
  rw [← e]
  exact H

#print axioms moment_factorial
#print axioms intJ_three_term
#print axioms positive_holomorphic_diagonal

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.ActualPositiveHolomorphicWeights20261112.moment_factorial,
    `ImbalancedChen.Part3.ActualPositiveHolomorphicWeights20261112.intJ_three_term,
    `ImbalancedChen.Part3.ActualPositiveHolomorphicDiagonal20261112.positive_holomorphic_diagonal]
  let namesJson := fun names : Array Name => Json.arr (names.map fun n => Json.str n.toString)
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Json := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some declaration := env.find? name | throwError "Missing dependency {name}"
    let typeConstants := declaration.type.getUsedConstants
    let value := declaration.value? true
    let valueConstants := value.map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? name with
      | some index => env.header.moduleNames[index]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str name.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson typeConstants),
      ("proof_value_constants", namesJson valueConstants),
      ("has_value", Json.bool value.isSome)])
    for dependency in typeConstants ++ valueConstants do
      let declaringModule := (env.getModuleIdxFor? dependency).map (fun i => env.header.moduleNames[i]!)
      if declaringModule.any (fun m => (`ImbalancedChen).isPrefixOf m) && !seen.contains dependency then
        pending := pending.push dependency
  let payload := Json.mkObj [
    ("roots", namesJson roots),
    ("scope", Json.str "Declaring modules under ImbalancedChen, with external constants as boundary leaves."),
    ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "holomorphic_diagonal_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"HOLOMORPHIC_DIAGONAL_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
