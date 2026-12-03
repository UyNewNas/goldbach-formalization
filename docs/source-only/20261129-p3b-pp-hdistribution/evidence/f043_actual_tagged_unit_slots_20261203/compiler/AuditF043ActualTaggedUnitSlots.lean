import ImbalancedChen.P3BActualTaggedUnitSlots
import Lean

open ImbalancedChen ImbalancedChen.Part3 Finset
open ImbalancedChen.P3BActualMediumFamily ImbalancedChen.P5Z.HBRightClosedDyadicRoles
open ImbalancedChen.P3BActualSmoothFourierInsertion ImbalancedChen.P3BActualSmoothCarrierWidening
open ImbalancedChen.P3BActualTaggedRankTwo ImbalancedChen.P3BActualTaggedUnitSlots
open ImbalancedChen.P3BActualTaggedSmallProduct
open scoped Classical BigOperators
open private third_slot_gates from ImbalancedChen.P3BActualTaggedSmallProduct
open private endAt from ImbalancedChen.P3BActualTaggedUnitSlots

example {N cap : ℕ} {w z ζ κ : ℝ} {d : MediumAtom}
    (hN : 2 ≤ N) (hx : 1 < d.scale) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκmax : κ ≤ (ζ/2000)/200) (hU : 1 ≤ d.U) (hUlo : d.scale^(2*ζ) ≤ d.U)
    (hNx : (N:ℝ) ≤ d.scale^(1+κ)) :
    smallProductModuli N cap w z ζ d ⊆ unitSlotModuli N cap w z ζ d := by
  intro q hq
  obtain ⟨hq, hsize⟩ := mem_filter.mp hq
  have hSq := P4AUpperTaggedBetaAttachment.support_squarefree _ _ _ _ (mem_sdiff.mp hq).1
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (Nat.pos_of_ne_zero hSq.ne_zero)
  refine mem_filter.mpr ⟨hq, 2, ?_⟩
  have hg := third_slot_gates hN hx hζ hζmax hκmax hU hUlo hq1
    (by simpa only [mul_comm] using hsize) hNx
  simpa [unitSlotLegal, endAt] using hg

/- The middle placement gives a uniform x^(7/25) window even when
q*U crosses the earlier cutoff on the actual Medium range. -/
example {N q : ℕ} {ζ κ : ℝ} {d : MediumAtom}
    (hN : 2 ≤ N) (hq : 0 < q) (hx : 1 < d.scale)
    (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000) (hκmax : κ ≤ (ζ/2000)/200)
    (hU : 1 ≤ d.U) (hUlo : d.scale^(2*ζ) ≤ d.U)
    (hUhi : d.U ≤ d.scale^(1/3+ζ/2)) (hNx : (N:ℝ) ≤ d.scale^(1+κ))
    (hqmax : (q:ℝ) ≤ d.scale^(7/25:ℝ)) :
    unitSlotLegal N ζ d 1 q := by
  have hx0 := zero_lt_one.trans hx
  have hU0 := zero_lt_one.trans_le hU
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hlog := Real.log_pos hx
  have hUlog := Real.log_le_log hU0 hUhi
  have hql := Real.log_le_log hq0 hqmax
  have hNl := Real.log_le_log hN0 hNx
  rw [Real.log_rpow hx0] at hUlog hql hNl
  have hζl := mul_le_mul_of_nonneg_right hζmax hlog.le
  have hκl := mul_le_mul_of_nonneg_right hκmax hlog.le
  have hn : ImbalancedChen.P5Z.U1011OriginalFifteenMediumNumericGates.NumericGates N
      d.scale d.U 1 q 1 (ζ/2000) := by
    simp only [ImbalancedChen.P5Z.U1011OriginalFifteenMediumNumericGates.NumericGates,
      mul_one, one_pow, Real.one_rpow]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        1 < d.scale^(2*ζ - ζ/2000) := Real.one_lt_rpow hx (by linarith)
        _ = d.scale^(2*ζ)*d.scale^(-(ζ/2000)) := by rw [sub_eq_add_neg, Real.rpow_add hx0]
        _ ≤ d.U*d.scale^(-(ζ/2000)) := mul_le_mul_of_nonneg_right hUlo (by positivity)
    · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by positivity) hq0.ne', Real.log_pow, Real.log_rpow hx0]
      push_cast
      nlinarith only [hUlog, hql, hζl, hlog]
    · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hU0.ne',
        Real.log_rpow hN0, Real.log_pow, Real.log_rpow hx0]
      push_cast
      nlinarith only [hUlog, hql, hNl, hζl, hκl, hlog]
    · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hU0, Real.log_rpow hq0,
        Real.log_rpow hx0]
      nlinarith only [hUlog, hql, hζl, hlog]
  simpa [unitSlotLegal, endAt, Fin.ext_iff] using hn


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
      (∑ C ∈ s.ownerBank, ∑ q ∈ unitSlotModuli s.N cap w z ζ (s.ownerAtom C),
        (ρ q : ℂ) * (s.ownerAtom C).discrepancy q) +
      (∑ C ∈ s.ownerBank, ∑ q ∈ Q with ∀ j, ¬ unitSlotLegal s.N ζ (s.ownerAtom C) j q,
        (ρ q : ℂ) * (s.ownerAtom C).discrepancy q)) := by
  intro Q ρ
  rw [s.mode_error_eq_sum_medium_discrepancies hN hwidth hU hCaps, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro C _
  simpa only [unitSlotModuli, Q, not_exists] using (sum_filter_add_sum_filter_not Q
    (fun q => ∃ j, unitSlotLegal s.N ζ (s.ownerAtom C) j q)
    (fun q => (ρ q : ℂ) * (s.ownerAtom C).discrepancy q)).symm

#print axioms ImbalancedChen.P3BActualTaggedUnitSlots.eventually_tagged_unitSlot_occupied_medium_modes

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.P3BActualTaggedUnitSlots.eventually_tagged_unitSlot_occupied_medium_modes]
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
  liftIO <| IO.FS.writeFile "f043_tagged_unit_slots_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_TAGGED_UNIT_SLOTS_GRAPH_WRITTEN nodes={nodes.size}"

