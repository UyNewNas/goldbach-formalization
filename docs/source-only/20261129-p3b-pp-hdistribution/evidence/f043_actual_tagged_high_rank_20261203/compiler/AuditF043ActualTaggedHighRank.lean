import ImbalancedChen.P3BActualTaggedHighRank
import Lean

open ImbalancedChen ImbalancedChen.Part3 Finset
open ImbalancedChen.P3BActualTaggedHighRank ImbalancedChen.P3BActualTaggedRankTwo
open ImbalancedChen.P3BActualMediumFamily ImbalancedChen.P3BActualSmoothCarrierWidening
open ImbalancedChen.P3BActualSmoothBlockOrders ImbalancedChen.P3BActualSmoothFourierInsertion
open ImbalancedChen.P5Z.HBRightClosedDyadicRoles
open scoped Classical BigOperators

example {N cap K : ℕ} (hN : 2 ≤ N) {w tau ell width : ℝ} (hell : ell ≤ 1/1000)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool)
    (j : Fin 2 → ℕ) (order : Fin 2 → Fin 3) (pair : List Block × List Block)
    (xi : EuclideanSpace ℝ (Fin 2)) :
    let z := (N : ℝ) ^ (19 / 96 : ℝ)
    let L := (N : ℝ) ^ ell
    let ρ := P4AUpperTaggedBetaAttachment.rho keep tag N cap w z tau L
    let Q := P4AUpperTaggedBetaAttachment.support N cap w z
    finiteProductSignedError (widenedCarrier width N) (Q \ paidModuli N cap w z)
      N (fun q => (ρ q : ℂ)) (modeBlockMass K N j order pair xi) =
      ∑ key ∈ highCells keep tag N cap w z tau, ∑ a ∈ actualSmallRosserSupport N cap w,
        ∑ d ∈ P4AUpperTaggedParityCompiler.«universe» N cap w z
          with P4AUpperTaggedParityCompiler.label tag N tau d = key,
          if (N : ℝ) ^ (21 / 100 : ℝ) < (↑(a * d) : ℝ) then
            (signAttachedCoefficient ((-1 : ℝ) ^ key.2.length)
              (actualSmallRosserMinus N cap w L a) (actualSmallRosserPlus N cap w L a) : ℂ) *
                ∑ b ∈ widenedCarrier width N,
                  modeBlockMass K N j order pair xi b * finiteProductKernel (a * d) N b
          else 0 :=
  sum_nonpaid_tagged_eq_cells hN hell keep tag
    (fun q => ∑ b ∈ widenedCarrier width N,
      modeBlockMass K N j order pair xi b * finiteProductKernel q N b)

#print axioms ImbalancedChen.P3BActualTaggedHighRank.sum_nonpaid_tagged_eq_cells
#print axioms ImbalancedChen.P3BActualTaggedHighRank.high_cell_upper_endpoint

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P3BActualTaggedHighRank.sum_nonpaid_tagged_eq_cells,
    `ImbalancedChen.P3BActualTaggedHighRank.high_cell_upper_endpoint]
  let accepted : Array Name := #[
    `ImbalancedChen.P3BActualTaggedRankTwo.nonpaid_active_factors,
    `ImbalancedChen.P4AUpperTaggedBetaAttachment.rho_at_product,
    `ImbalancedChen.P4AUpperTaggedBetaAttachment.product_unique,
    `ImbalancedChen.P4AUpperTaggedParityCompiler.active_has_raw_witness,
    `ImbalancedChen.P2LowerFiniteCellRounding.primeLabel_halfopen]
  for n in accepted do
    unless (env.find? n).isSome do throwError "Missing frontier {n}"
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
      if projectName d && !seen.contains d && !accepted.contains n then pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("accepted_frontier", namesJson accepted), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f043_tagged_high_rank_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_TAGGED_HIGH_RANK_GRAPH_WRITTEN nodes={nodes.size}"

