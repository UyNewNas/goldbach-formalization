import ImbalancedChen.P3BActualRetainedMovingEndpointOrder

open Lean Elab Command in
set_option maxHeartbeats 6000000 in
run_elab do
  let env ← getEnv
  let some idx := env.getModuleIdx? `ImbalancedChen.P2OriginalFourthCapAffine
    | throwError "Missing extracted module"
  let hasOwner := (env.getModuleIdx? `ImbalancedChen.P2OriginalFourthCapProducerInterface).isSome
  let hasFrontier := (env.getModuleIdx? `ImbalancedChen.FirstExitFrontierTupleReindex).isSome
  logInfo m!"Original complete P2 owner imported: {hasOwner}; historical FirstExit reindex imported: {hasFrontier}"
  if hasOwner then throwError "Full owner imported; cut not demonstrated"
  for root in #[
      ``ImbalancedChen.P5Z.U1011OriginalSixteenPolicyBank.BoxCertificates.wholeBoxEligibleTest_sound,
      ``ImbalancedChen.P5Z.U1011OriginalW16FixedCellNative.fixed_family_upper,
      ``ImbalancedChen.P5Z.U1011OriginalSameQSeed.actual_retained_moving_W_mesh_inputs] do
    let mut pending := #[root]
    let mut visited : Std.HashSet Name := ∅
    let mut types : Std.HashSet Name := ∅
    let mut values : Std.HashSet Name := ∅
    let mut unresolved : Array Name := #[]
    let mut axioms : Array Name := #[]
    let mut oldNamespace : Array Name := #[]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if visited.contains n then continue
      visited := visited.insert n
      if n.toString.startsWith "ImbalancedChen.P2OriginalFourthCapProducerInterface." then
        oldNamespace := oldNamespace.push n
        unless env.getModuleIdxFor? n == some idx do
          throwError "Unexpected original namespace owner {n}"
      match env.checked.get.find? n with
      | none => unresolved := unresolved.push n
      | some ci =>
        for k in ci.type.getUsedConstants do
          types := types.insert k
          pending := pending.push k
        if let some v := ci.value? (allowOpaque := true) then
          for k in v.getUsedConstants do
            values := values.insert k
            pending := pending.push k
        match ci with
        | .axiomInfo _ => axioms := axioms.push n
        | .inductInfo v => pending := pending ++ v.ctors.toArray
        | _ => pure ()
    logInfo m!"ROOT {root}; refs {visited.size}; type refs {types.size}; value refs {values.size}; unresolved {unresolved.toList}"
    logInfo m!"Original producer namespace references owned by extracted module: {oldNamespace.toList}"
    logInfo m!"AXIOMS {(axioms.qsort Name.lt).toList}"
    unless unresolved.isEmpty do throwError "Unresolved declaration references"
    for n in axioms do
      unless n == `propext || n == `Classical.choice || n == `Quot.sound do throwError "Unexpected axiom {n}"
    if root == ``ImbalancedChen.P5Z.U1011OriginalSameQSeed.actual_retained_moving_W_mesh_inputs then
      for n in #[
          ``ImbalancedChen.P5Z.U1011OriginalSixteenNearCapBoxProfiles.rational_parameters,
          ``ImbalancedChen.P5Z.U1011OriginalSameQSeed.retained_moving_W_common_mesh_inputs,
          ``ImbalancedChen.P5Z.U1011OriginalSixteenArithmeticProducts.coordinates_strictAnti] do
        logInfo m!"ACTUAL {n} value reference {values.contains n}"
        unless values.contains n do throwError "Missing actual supplier {n}"
