import ImbalancedChen.Part3OriginalHolomorphicBasisMass
import Lean

noncomputable section
open ImbalancedChen.Part3.OriginalHolomorphicBasisMass20261112
open ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112
open ImbalancedChen.Part3.OriginalHolomorphicCuspFrames20261110
open scoped MatrixGroups BigOperators ImbalancedChen.Part3.OriginalHolomorphicPeterssonSpace20261112

example (N : ℕ) [NeZero N] {m : ℕ} (hm : 0 < m) (g : SL(2, ℤ)) :
    (4 * Real.pi) * (∑ i, ‖frameR N (NeZero.pos N) 1 (formsBasis N 1 i) g m‖ ^ 2) ≤
      basisCost N m g := by
  simpa [Real.Gamma_one] using basis_mass N 0 hm g

end

#print axioms ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b.highStrip_chart_map_measure
#print axioms ImbalancedChen.Part3.OriginalPeterssonHighStrip20261112.energy_carrier
#print axioms ImbalancedChen.Part3.OriginalPeterssonHighStrip20261112.translated_cell
#print axioms ImbalancedChen.Part3.OriginalPeterssonHighStrip20261112.frame_energy_eq
#print axioms ImbalancedChen.Part3.OriginalPeterssonHighStrip20261112.high_strip_energy
#print axioms ImbalancedChen.Part3.OriginalHighStripFourierMass20261112.horizontal_square
#print axioms ImbalancedChen.Part3.OriginalHighStripFourierMass20261112.strip_fourier_mass
#print axioms ImbalancedChen.Part3.OriginalHolomorphicBasisMass20261112.raw_bound
#print axioms ImbalancedChen.Part3.OriginalHolomorphicBasisMass20261112.fourier_functional
#print axioms ImbalancedChen.Part3.OriginalHolomorphicBasisMass20261112.basis_mass

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.ActualHighStripCircleMeasure20261026b.highStrip_chart_map_measure,
    `ImbalancedChen.Part3.OriginalPeterssonHighStrip20261112.energy_carrier,
    `ImbalancedChen.Part3.OriginalPeterssonHighStrip20261112.translated_cell,
    `ImbalancedChen.Part3.OriginalPeterssonHighStrip20261112.frame_energy_eq,
    `ImbalancedChen.Part3.OriginalPeterssonHighStrip20261112.high_strip_energy,
    `ImbalancedChen.Part3.OriginalHighStripFourierMass20261112.horizontal_square,
    `ImbalancedChen.Part3.OriginalHighStripFourierMass20261112.strip_fourier_mass,
    `ImbalancedChen.Part3.OriginalHolomorphicBasisMass20261112.raw_bound,
    `ImbalancedChen.Part3.OriginalHolomorphicBasisMass20261112.fourier_functional,
    `ImbalancedChen.Part3.OriginalHolomorphicBasisMass20261112.basis_mass]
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
  liftIO <| IO.FS.writeFile "f041_holomorphic_basis_mass_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_HOLOMORPHIC_BASIS_MASS_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
