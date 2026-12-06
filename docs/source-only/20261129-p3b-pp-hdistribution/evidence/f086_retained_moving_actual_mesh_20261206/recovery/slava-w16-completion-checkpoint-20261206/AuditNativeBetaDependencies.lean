import ImbalancedChen.P5ZU1011OriginalW16SmallBetaMonomials

open Lean Elab Command in
set_option maxHeartbeats 4000000 in
run_elab do
  let env ← getEnv
  let root := ``ImbalancedChen.P5Z.U1011OriginalW16SmallBetaMonomials.actual_W16_beta_attached_monomials
  let some ri := env.checked.get.find? root | throwError "Missing root"
  let some rv := ri.value? (allowOpaque := true) | throwError "Missing proof value"
  let project (n : Name) := n.toString.startsWith "ImbalancedChen." ||
    n.toString.startsWith "MathlibNt." || n.toString.startsWith "_private.ImbalancedChen." ||
    n.toString.startsWith "_private.MathlibNt."
  logInfo m!"DIRECT TYPE PROJECT {(ri.type.getUsedConstants.filter project).toList}"
  logInfo m!"DIRECT VALUE PROJECT {(rv.getUsedConstants.filter project).toList}"
  let mut pending := #[root]
  let mut visited : Std.HashSet Name := ∅
  let mut typeRefs : Std.HashSet Name := ∅
  let mut valueRefs : Std.HashSet Name := ∅
  let mut unresolved : Array Name := #[]
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if visited.contains n then
      continue
    visited := visited.insert n
    match env.checked.get.find? n with
    | none => unresolved := unresolved.push n
    | some info =>
      for k in info.type.getUsedConstants do
        typeRefs := typeRefs.insert k
        pending := pending.push k
      if let some val := info.value? (allowOpaque := true) then
        for k in val.getUsedConstants do
          valueRefs := valueRefs.insert k
          pending := pending.push k
      match info with
      | .axiomInfo _ => axioms := axioms.push n
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | _ => pure ()
  logInfo m!"TRANSITIVE TYPE/VALUE REFERENCES: {visited.size}; unique type refs: {typeRefs.size}; unique value refs: {valueRefs.size}; unresolved: {unresolved.toList}"
  logInfo m!"RAW AXIOM REFERENCES: {(axioms.qsort Name.lt).toList}"
  for n in #[
    ``ImbalancedChen.P5Z.U1011OriginalW16SmallBetaMonomials.active_small_beta_data,
    ``ImbalancedChen.P5Z.U1011OriginalW16ResidueUniform.actual_W16_factors_uniform_residue,
    ``ImbalancedChen.P5Z.U1011OriginalW16FactorMonomials.actual_W16_factorization_monomials,
    ``ImbalancedChen.P5Z.U1011OriginalW16NativeCompletion.actual_W16_complete_factors,
    ``ImbalancedChen.P5Z.U1011OriginalW16AttachedWellSupport.native_attached_well_support,
    ``ImbalancedChen.Part3.ActualWResidualCompletion.complete_correct] do
    logInfo m!"REFERENCE {n}: {visited.contains n}; type {typeRefs.contains n}; value {valueRefs.contains n}"
    unless visited.contains n do throwError "Missing expected real dependency {n}"
  unless unresolved.isEmpty do throwError "Unresolved references"
  for n in axioms do
    unless n == `propext || n == `Classical.choice || n == `Quot.sound do
      throwError "Unexpected axiom {n}"
