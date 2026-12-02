import ImbalancedChen.Part3InfinityZeroActualQuotientL2
import ImbalancedChen.Part3CompactCuspParabolicTraceIdentity
import ImbalancedChen.P3BM001ActualSquareE2W4PoissonCusp
import Lean

open Set MeasureTheory
open scoped BigOperators
open ImbalancedChen.Part3 (MediumAtom)
open ImbalancedChen.Part3.M001 (F041BetaKey)
open ImbalancedChen.Part3.InfinityZeroActualQuotientL220261026b
open ImbalancedChen.Part3.CompactCuspParabolicL220261025a
open ImbalancedChen.Part3.InfinityZeroActualFiberGeometricPair20261026a
open ImbalancedChen.Part3.OriginalSmoothPoissonTail

theorem audit_actual_b15_mixed_L2 (a : MediumAtom) (key : F041BetaKey) (hz : 0 < key.2)
    (m : ℕ) (hm : 0 < m) (negativeM : Bool) (ψ φ : ℝ → ℂ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (hpψ : tsupport ψ ⊆ Ioi (0 : ℝ))
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) (hpφ : tsupport φ ⊆ Ioi (0 : ℝ)) :
    letI : NeZero key.2 := ⟨hz.ne'⟩
    let h := if negativeM then -(a.residue * key.1) else a.residue * key.1
    h < 0 → ∃ C : ℕ+,
      inner ℂ (compactCuspPoincareL2 key.2 m ψ hψ hcψ hpψ)
        (zeroCuspPoincareL2 key.2 hz h φ hφ hcφ hpφ) =
        ∑ d ∈ Finset.Icc (1 : ℕ+) C,
          (if key.2.Coprime (d : ℕ) then
            kloosterman (d : ℕ) (-(m : ℤ) * inverseResidue (d : ℕ) (key.2 : ℤ)) (-h)
          else 0) *
            ∫ x : ℝ, ∫ y : ℝ, mixedOrbitKernel key.2 (d : ℕ) m h ψ φ (x, y) := by
  let _ : NeZero key.2 := ⟨hz.ne'⟩
  intro h hh
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hne : (m : ℤ) ≠ h := (hh.trans hm').ne'
  obtain ⟨C, hc⟩ := mixed_L2_inner_eq_finite_geometric key.2 hz (m : ℤ) h ψ φ hψ hcψ hpψ hφ hcφ hpφ
  exact ⟨C, by simpa only [if_neg (fun e : key.2 = 1 ∧ (m : ℤ) = h => hne e.2), zero_add] using hc⟩

#print axioms audit_actual_b15_mixed_L2
#print axioms ImbalancedChen.Part3.Gamma0CompactTensorPoincareLocalFinite20261025a.finite_effective_compact_hits
#print axioms ImbalancedChen.Part3.Gamma0CompactGlobalOverlap20261025a.compact_seed_uniform_finite_support
#print axioms ImbalancedChen.Part3.CompactCuspQuotientGeometricPairing20261025a.actualCompactPoincare_eq_parabolicTrace
#print axioms ImbalancedChen.Part3.CompactCuspParabolicL220261025a.compactCuspPoincare_memLp_two
#print axioms ImbalancedChen.Part3.CompactCuspParabolicPairing20261025a.compactCusp_trace_global_bound
#print axioms ImbalancedChen.Part3.InfinityZeroActualQuotientGeometricAssembly20261026b.mixed_quotient_pairing_unfolding
#print axioms ImbalancedChen.Part3.InfinityZeroActualQuotientGeometricAssembly20261026b.mixed_quotient_pairing_eq_finite_geometric
#print axioms ImbalancedChen.Part3.InfinityZeroActualQuotientL220261026b.zeroCuspPoincare_memLp_two
#print axioms ImbalancedChen.Part3.InfinityZeroActualQuotientL220261026b.mixed_L2_inner_eq_finite_geometric

open Lean Elab Command

run_cmd do
  let env := (← getEnv).setExporting false
  let roots : Array Name := #[`ImbalancedChen.Part3.Gamma0CompactTensorPoincareLocalFinite20261025a.finite_effective_compact_hits,
    `ImbalancedChen.Part3.Gamma0CompactGlobalOverlap20261025a.compact_seed_uniform_finite_support,
    `ImbalancedChen.Part3.CompactCuspQuotientGeometricPairing20261025a.actualCompactPoincare_eq_parabolicTrace,
    `ImbalancedChen.Part3.CompactCuspParabolicL220261025a.compactCuspPoincare_memLp_two,
    `ImbalancedChen.Part3.CompactCuspParabolicPairing20261025a.compactCusp_trace_global_bound,
    `ImbalancedChen.Part3.InfinityZeroActualQuotientGeometricAssembly20261026b.mixed_quotient_pairing_unfolding,
    `ImbalancedChen.Part3.InfinityZeroActualQuotientGeometricAssembly20261026b.mixed_quotient_pairing_eq_finite_geometric,
    `ImbalancedChen.Part3.InfinityZeroActualQuotientL220261026b.zeroCuspPoincare_memLp_two,
    `ImbalancedChen.Part3.InfinityZeroActualQuotientL220261026b.mixed_L2_inner_eq_finite_geometric,
    `audit_actual_b15_mixed_L2]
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
  liftIO <| IO.FS.writeFile "f041_mixed_quotient_L2_declaration_graph.json" (payload.pretty ++ "\n")
  logInfo m!"F041_MIXED_QUOTIENT_L2_DECLARATION_GRAPH_WRITTEN nodes={nodes.size}"
