import ImbalancedChen.P5ZU1011OriginalW16NearCapSmallBeta
import ImbalancedChen.P5ZU1011OriginalFifteenNearCapNative

open Lean Elab Command in
set_option maxHeartbeats 6000000 in
run_elab do
  let env ← getEnv
  let hasOwner := (env.getModuleIdx? `ImbalancedChen.P2OriginalFourthCapProducerInterface).isSome
  let hasFrontier := (env.getModuleIdx? `ImbalancedChen.FirstExitFrontierTupleReindex).isSome
  logInfo m!"Full P2 owner imported: {hasOwner}; historical FirstExit reindex imported: {hasFrontier}"
  if hasOwner || hasFrontier then throwError "Unexpected historical import"
  for root in #[
      ``ImbalancedChen.P5Z.U1011OriginalW16NearCapSmallBeta.fixed_beta_attached_monomials,
      ``ImbalancedChen.P5Z.U1011OriginalFifteenNearCapNative.native_family_upper] do
    let mut pending := #[root]
    let mut visited : Std.HashSet Name := ∅
    let mut types : Std.HashSet Name := ∅
    let mut values : Std.HashSet Name := ∅
    let mut unresolved : Array Name := #[]
    let mut axioms : Array Name := #[]
    let some ci := env.checked.get.find? root | throwError "Missing root {root}"
    let some v := ci.value? (allowOpaque := true) | throwError "Missing proof value {root}"
    logInfo m!"DIRECT PROJECT VALUE REFERENCES {root}: {(v.getUsedConstants.filter fun n => n.toString.startsWith "ImbalancedChen.").toList}"
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if visited.contains n then continue
      visited := visited.insert n
      match env.checked.get.find? n with
      | none => unresolved := unresolved.push n
      | some c =>
        for k in c.type.getUsedConstants do
          types := types.insert k
          pending := pending.push k
        if let some val := c.value? (allowOpaque := true) then
          for k in val.getUsedConstants do
            values := values.insert k
            pending := pending.push k
        match c with
        | .axiomInfo _ => axioms := axioms.push n
        | .inductInfo i => pending := pending ++ i.ctors.toArray
        | _ => pure ()
    logInfo m!"ROOT {root}; refs {visited.size}; type refs {types.size}; value refs {values.size}; unresolved {unresolved.toList}"
    logInfo m!"AXIOMS {(axioms.qsort Name.lt).toList}"
    unless unresolved.isEmpty do throwError "Unresolved references"
    for n in axioms do
      unless n == `propext || n == `Classical.choice || n == `Quot.sound do throwError "Unexpected axiom {n}"
    if root == ``ImbalancedChen.P5Z.U1011OriginalW16NearCapSmallBeta.fixed_beta_attached_monomials then
      for n in #[
          ``ImbalancedChen.P5Z.U1011OriginalW16NearCapFactors.fixed_factors_uniform_residue,
          ``ImbalancedChen.P5Z.U1011OriginalW16NearCapFactors.fixed_complete_factors,
          ``ImbalancedChen.P5Z.U1011OriginalW16NearCapSupport.attached_well_support,
          ``ImbalancedChen.P5Z.U1011OriginalW16SmallBetaMonomials.active_small_beta_data,
          ``ImbalancedChen.Part3.ActualWResidualCompletion.complete_correct] do
        logInfo m!"EXPECTED {n}; type {types.contains n}; value {values.contains n}"
  #check ImbalancedChen.P5Z.U1011OriginalFifteenNearCapNative.estimator_same_coefficient
