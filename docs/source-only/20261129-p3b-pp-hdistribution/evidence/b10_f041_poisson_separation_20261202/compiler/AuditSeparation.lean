import ImbalancedChen.P3BM001ActualSquareE2W4PoissonSeparation
import Lean

#print axioms P3Period64NativeReconstructionSourceOnly.actual_global_separation_hasSum
#print axioms P3Period64NativeReconstructionSourceOnly.actual_common_packet_hasSum
#print axioms P3ActualWeightedSpectralBudgetSourceOnly.actual_square_budget_absorbed
#print axioms ImbalancedChen.Part3.M001.f041ActualBeta_signedPoissonBlock_hasSum
#print axioms ImbalancedChen.Part3.M001.f041_occupied_signedPoisson_fourier_cost

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`P3Period64NativeReconstructionSourceOnly.actual_global_separation_hasSum,
    `P3Period64NativeReconstructionSourceOnly.actual_common_packet_hasSum,
    `P3ActualWeightedSpectralBudgetSourceOnly.actual_square_budget_absorbed,
    `ImbalancedChen.Part3.M001.f041ActualBeta_signedPoissonBlock_hasSum,
    `ImbalancedChen.Part3.M001.f041_occupied_signedPoisson_fourier_cost]
  let projectName := fun n : Name =>
    (`ImbalancedChen).isPrefixOf n || n.toString.startsWith "_private.ImbalancedChen." ||
    n.toString.startsWith "P3CompactCoordinateSourceOnly." ||
    n.toString.startsWith "P3NativePeriod64SamplingSourceOnly." ||
    n.toString.startsWith "P3ActualSampledLatticeSourceOnly." ||
    n.toString.startsWith "P3Period64NativeReconstructionSourceOnly." ||
    n.toString.startsWith "P3ActualWeightedSpectralBudgetSourceOnly."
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
    let ts := ci.type.getUsedConstants
    let vs := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson ts),
      ("proof_value_constants", namesJson vs),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in ts ++ vs do
      if projectName d && !seen.contains d then pending := pending.push d
  let payload := Json.mkObj [
    ("roots", namesJson roots),
    ("scope", Json.str "Project declarations recursively expanded with separate type and proof-value edges; external declarations remain recorded boundary leaves. Kernel replay covers the new modules; imported suppliers retain their prior receipts."),
    ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "f041_separation_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_SEPARATION_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
