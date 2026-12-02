import ImbalancedChen.Part3InfinityZeroActualFiniteGeometricAssembly
import ImbalancedChen.P3BM001ActualSquareE2W4PoissonCusp
import Batteries.Tactic.OpenPrivate
import Lean

open ImbalancedChen.Part3.InfinityZeroActualAllDenominatorAssembly20261026b
open ImbalancedChen.Part3.InfinityZeroActualFiniteGeometricAssembly20261026b
open ImbalancedChen.Part3.InfinityZeroActualFiberGeometricPair20261026a
open ImbalancedChen.Part3.OriginalNonzeroCuspOneSource20261102
open ImbalancedChen.Part3 (MediumAtom)
open ImbalancedChen.Part3.M001
open MeasureTheory Set
open private kloosterman_both_negative from ImbalancedChen.P3BM001ActualSquareE2W4PoissonCusp

-- The actual B15 arithmetic over all relevant denominators with a common cutoff.
theorem auditActualB15OppositeAllDenominator
    (a : MediumAtom) (q : F041BetaKey) (m : ℕ) (hm : 0 < m)
    (hz : 0 < q.2) (negativeM : Bool) (ψ φ : ℝ → ℂ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (hposψ : tsupport ψ ⊆ Ioi (0 : ℝ))
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) (hposφ : tsupport φ ⊆ Ioi (0 : ℝ))
    (lowφ lowψ : ℝ) (hlowφ : 0 < lowφ) (hlowψ : 0 < lowψ)
    (hfloorφ : ∀ t, φ t ≠ 0 → lowφ ≤ t) (hfloorψ : ∀ t, ψ t ≠ 0 → lowψ ≤ t)
    (C : ℕ+) (hC : 1 / (lowφ * lowψ) < (C : ℝ)) :
    let h := if negativeM then -(a.residue * q.1) else a.residue * q.1
    h < 0 →
    (∫ y : ℝ, mixedActualPairSlice q.2 hz (m : ℤ) h ψ φ y) =
      ∑ d ∈ Finset.Icc (1 : ℕ+) C,
        (if hgate : q.2.Coprime (d : ℕ) then
          P3Period64NativeReconstructionSourceOnly.e (-(h : ℝ) / (q.2 : ℝ)) *
            cuspOneMatrixSum q.2 (d : ℕ) hgate (m : ℤ) h
        else 0) *
          ∫ x : ℝ, ∫ y : ℝ, mixedOrbitKernel q.2 (d : ℕ) (m : ℤ) h ψ φ (x, y) := by
  intro h hh
  have hdiag : ¬ (q.2 = 1 ∧ (m : ℤ) = h) := by
    rintro ⟨_, hm_eq⟩
    omega
  rw [integrated_mixedActualPairSlice_eq_finite_geometric_of_cutoff q.2 hz (m : ℤ) h ψ φ
    hψ hcψ hposψ hφ hcφ hposφ lowφ lowψ hlowφ hlowψ hfloorφ hfloorψ C hC,
    if_neg hdiag, zero_add]
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  split_ifs with hgate
  · rw [neg_mul, kloosterman_both_negative]
    simpa only [neg_div] using physical_kloosterman_eq_cuspOne q.2 (d : ℕ) hz hgate (m : ℤ) h
  · rfl

#print axioms actualPoincare_zeroChart_eq_all_fibers
#print axioms actualZeroFiber_zero_denominator
#print axioms integrated_mixedActualPairSlice_eq_finite_geometric_of_cutoff
#print axioms integrated_mixedActualPairSlice_eq_finite_geometric
#print axioms auditActualB15OppositeAllDenominator

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[
    `ImbalancedChen.Part3.InfinityZeroActualAllDenominatorAssembly20261026b.actualPoincare_zeroChart_eq_all_fibers,
    `ImbalancedChen.Part3.InfinityZeroActualFiniteGeometricAssembly20261026b.actualZeroFiber_zero_denominator,
    `ImbalancedChen.Part3.InfinityZeroActualFiniteGeometricAssembly20261026b.integrated_mixedActualPairSlice_eq_finite_geometric_of_cutoff,
    `ImbalancedChen.Part3.InfinityZeroActualFiniteGeometricAssembly20261026b.integrated_mixedActualPairSlice_eq_finite_geometric,
    `auditActualB15OppositeAllDenominator]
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
    let valueConstants := (ci.value? true).map Expr.getUsedConstants |>.getD #[]
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx]!
      | none => env.header.mainModule
    nodes := nodes.push (Json.mkObj [
      ("name", Json.str n.toString),
      ("module", Json.str moduleName.toString),
      ("type_constants", namesJson typeConstants),
      ("proof_value_constants", namesJson valueConstants),
      ("has_value", Json.bool (ci.value? true).isSome)])
    for d in typeConstants ++ valueConstants do
      let supplierModule := (env.getModuleIdxFor? d).map (fun idx => env.header.moduleNames[idx]!)
      if supplierModule.any (fun m => (`ImbalancedChen).isPrefixOf m) && !seen.contains d then
        pending := pending.push d
  let payload := Json.mkObj [("roots", namesJson roots), ("nodes", Json.arr nodes)]
  liftIO <| IO.FS.writeFile "all_denominator_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"ALL_DENOMINATOR_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
