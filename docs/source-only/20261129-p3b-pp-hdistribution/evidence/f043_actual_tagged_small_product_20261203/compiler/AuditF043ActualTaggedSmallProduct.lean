import ImbalancedChen.P3BActualTaggedSmallProduct
import Lean

open ImbalancedChen ImbalancedChen.Part3 Finset
open ImbalancedChen.P3BActualMediumFamily ImbalancedChen.P5Z.HBRightClosedDyadicRoles
open ImbalancedChen.P3BActualSmoothFourierInsertion ImbalancedChen.P3BActualSmoothCarrierWidening
open ImbalancedChen.P3BActualTaggedRankTwo ImbalancedChen.P3BActualTaggedSmallProduct
open scoped Classical BigOperators

example {K cap : ℕ} {b trim width ζ w z tau L : ℝ} (s : Row K b trim width ζ)
    (hN : 2 ≤ s.N) (hwidth : 0 < width) (hU : (1:ℝ) < ((2^s.k:ℕ):ℝ))
    (hCaps : ∀ p₀ p₁ : List ℕ, List.Forall₂ Owns s.pair.1 p₀ →
      List.Forall₂ Owns s.pair.2 p₁ → p₀.prod ≤ s.N ∧ p₁.prod ≤ s.N)
    (keep : List ℕ → Bool) (tag : ℕ → List Bool) :
    let Q := P4AUpperTaggedBetaAttachment.support s.N cap w z \ paidModuli s.N cap w z
    let ρ := P4AUpperTaggedBetaAttachment.rho keep tag s.N cap w z tau L
    finiteProductSignedError (widenedCarrier width s.N) Q s.N (fun q => (ρ q : ℂ))
      (modeBlockMass K s.N s.j s.order s.pair s.xi) =
    s.modeScalar * (
      (∑ C ∈ s.ownerBank, ∑ q ∈ smallProductModuli s.N cap w z ζ (s.ownerAtom C),
        (ρ q : ℂ) * (s.ownerAtom C).discrepancy q) +
      (∑ C ∈ s.ownerBank, ∑ q ∈ Q with
        (s.ownerAtom C).scale^(1/2-ζ) < ((q : ℕ) : ℝ)*(s.ownerAtom C).U,
        (ρ q : ℂ) * (s.ownerAtom C).discrepancy q)) := by
  intro Q ρ
  rw [s.mode_error_eq_sum_medium_discrepancies hN hwidth hU hCaps, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro C _
  simpa only [smallProductModuli, Q, not_le] using (sum_filter_add_sum_filter_not Q
    (fun q => (q : ℝ)*(s.ownerAtom C).U ≤ (s.ownerAtom C).scale^(1/2-ζ))
    (fun q => (ρ q : ℂ) * (s.ownerAtom C).discrepancy q)).symm

#print axioms ImbalancedChen.P3BActualTaggedSmallProduct.eventually_tagged_smallProduct_occupied_medium_modes

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P3BActualTaggedSmallProduct.eventually_tagged_smallProduct_occupied_medium_modes]
  let accepted : Array Name := #[
    `ImbalancedChen.P5Z.ActualCompactWordMediumReturn.eventually_actual_squarefree_tensor_saving,
    `ImbalancedChen.P3BActualMediumFamily.exists_actual_medium_family_nonmodulus_licences,
    `ImbalancedChen.P3BActualTaggedRankTwo.nonpaid_active_factors,
    `ImbalancedChen.P4AUpperTaggedBetaAttachment.support_squarefree,
    `ImbalancedChen.P4AUpperTaggedBetaAttachment.support_coprime_target,
    `ImbalancedChen.P4AUpperTaggedBetaAttachment.rho_abs_le_one,
    `ImbalancedChen.P5Z.ActualComputedWLocalScale.modeScalar_norm_le_log_sq]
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
  liftIO <| IO.FS.writeFile "f043_tagged_small_product_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_TAGGED_SMALL_PRODUCT_GRAPH_WRITTEN nodes={nodes.size}"

