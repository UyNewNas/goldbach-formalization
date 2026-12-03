import ImbalancedChen.P3BMarkedMediumSquarefreeReturn
import Lean

#print axioms ImbalancedChen.Part3.MarkedMediumSquarefreeReturn.eventually_squarefree_sub_medium_log_saving
#print axioms ImbalancedChen.Part3.MarkedMediumSquarefreeReturn.eventually_marked_box_squarefree_medium_log_saving

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.MarkedMediumSquarefreeReturn.eventually_squarefree_sub_medium_log_saving, `ImbalancedChen.Part3.MarkedMediumSquarefreeReturn.eventually_marked_box_squarefree_medium_log_saving]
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
  liftIO <| IO.FS.writeFile "f043_marked_medium_return_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F043_MARKED_MEDIUM_RETURN_GRAPH_WRITTEN nodes={nodes.size}"



open ImbalancedChen.Part3 ImbalancedChen.Part3.MarkedMediumSquarefreeReturn

noncomputable section

private def repeatedPrimeAtom : MediumAtom where
  U := 1
  V := 1
  Q1 := 7
  Q2 := 7
  Q3 := 1
  residue := 1
  intervalLo := 0
  intervalHi := 1
  alpha := fun _ => 1
  beta := fun _ => 1
  gamma1 := fun q => if q = 7 then 1 else 0
  gamma2 := fun q => if q = 7 then 1 else 0
  gamma3 := fun q => if q = 1 then 1 else 0

example : squarefreeSignedError repeatedPrimeAtom = 0 := by
  unfold squarefreeSignedError
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro c _
  have hsf : ¬Squarefree (7 * 7 * 1 : ℕ) := by
    intro h
    exact Nat.squarefree_iff_prime_squarefree.mp h 7 (by norm_num) (dvd_mul_right _ _)
  by_cases ha : a = 7 <;> by_cases hb : b = 7 <;> by_cases hc : c = 1 <;>
    simp [repeatedPrimeAtom, ha, hb, hc, hsf]

example (d : MediumAtom) (P : Unit → Finset ℕ) (W : ℕ → ℝ) (N cap rank : ℕ) (w L : ℝ) :
    (wholeBoxMedium d P W [] [] [] N cap rank w L).alphaCarrier = d.alphaCarrier ∧
      (wholeBoxMedium d P W [] [] [] N cap rank w L).betaCarrier = d.betaCarrier ∧
      (wholeBoxMedium d P W [] [] [] N cap rank w L).discrepancy =
        d.discrepancy := by
  exact ⟨rfl, rfl, rfl⟩

end
