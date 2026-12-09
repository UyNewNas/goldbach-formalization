import ImbalancedChen.Part3ActualQuotientMaassPeriod

namespace ImbalancedChen.Part3.M001
noncomputable section
open Set MeasureTheory Complex
open scoped MatrixGroups
open Gamma0QuotientCellPushforward20261025a Gamma0ActualConstantMode20261025a
open AllNormalizedCuspAnnihilator20261026b ActualInfinityCuspAnnihilator20261026b
open Gamma0ComplexL1PoincareUnfolding20261025a NormalizedCuspCompactPoincare20261026b
open NormalizedCuspCompactFourierFubini20261026b

/-- The classical zero constant term on every normalized frame places the
literal quotient L² representative in the actual B15 cusp subspace. -/
private theorem actual_cuspidal_toLp_mem (N : ℕ) [NeZero N]
    (U : Gamma0OrbitSpace N → ℂ) (hU : MemLp U 2 (carrierPushforward N))
    (hZero : ∀ (g : SL(2, ℤ)) (y : ℝ), 0 < y →
      frameFourier N (NeZero.pos N) g U 0 y = 0) :
    hU.toLp U ∈ allFrameCuspSubspace N (NeZero.pos N) := by
  rw [mem_allFrameCuspSubspace_iff]
  intro g ψ
  rw [L2.inner_def]
  calc
    _ = ∫ q, star (complexPoincare N
        (physicalFrameSeed N (NeZero.pos N) g 0 ψ.toFun) q) * U q ∂carrierPushforward N := by
      apply integral_congr_ae
      filter_upwards [frameZeroSeedL2_ae N (NeZero.pos N) g ψ, hU.coeFn_toLp] with q hq hu
      simp only [RCLike.inner_apply', ← Complex.star_def, hq, hu]
    _ = 0 := by
      rw [framePoincare_pairing_eq_fourier N _ g 0 ψ.toFun
        ψ.continuous ψ.compact ψ.positive U hU]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      rw [hZero g y hy, mul_zero, smul_zero]

/-- Build the actual HilbertBasis consumed by B15 from the very same
classical quotient eigenfunction representatives. Completeness of their
span is the classical spectral input, not proved by this declaration. -/
theorem actual_cuspidal_hilbertBasis_of_complete_family
    {ι : Type*} (N : ℕ) [NeZero N]
    (U : ι → Gamma0OrbitSpace N → ℂ)
    (hU : ∀ r, MemLp (U r) 2 (carrierPushforward N))
    (hZero : ∀ r (g : SL(2, ℤ)) (y : ℝ), 0 < y →
      frameFourier N (NeZero.pos N) g (U r) 0 y = 0)
    (hOrth : Orthonormal ℂ (fun r => (hU r).toLp (U r)))
    (hComplete : allFrameCuspSubspace N (NeZero.pos N) ≤
      (Submodule.span ℂ (Set.range (fun r => (hU r).toLp (U r)))).topologicalClosure) :
    ∃ basis : HilbertBasis ι ℂ (allFrameCuspSubspace N (NeZero.pos N)),
      ∀ r, (basis r : QuotientL2 N) = (hU r).toLp (U r) := by
  let K := allFrameCuspSubspace N (NeZero.pos N)
  let _ : CompleteSpace K := (allFrameCuspSubspace_closed N _).completeSpace_coe
  let v : ι → K := fun r => ⟨(hU r).toLp (U r),
    actual_cuspidal_toLp_mem N (U r) (hU r) (hZero r)⟩
  have hv : Orthonormal ℂ v :=
    (K.subtypeₗᵢ.orthonormal_comp_iff).mp hOrth
  have hmap : Submodule.map K.subtype (Submodule.span ℂ (Set.range v)) =
      Submodule.span ℂ (Set.range (fun r => (hU r).toLp (U r))) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    intro x _
    have hx : (x : QuotientL2 N) ∈
        (Submodule.span ℂ (Set.range (fun r => (hU r).toLp (U r)))).topologicalClosure := by
      exact hComplete x.property
    change (x : QuotientL2 N) ∈ (↑(Submodule.span ℂ (Set.range (fun r => (hU r).toLp (U r)))).topologicalClosure : Set (QuotientL2 N)) at hx
    rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hx
    change x ∈ (↑(Submodule.span ℂ (Set.range v)).topologicalClosure : Set K)
    rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨u, hu, hd⟩ := hx ε hε
    change u ∈ Submodule.span ℂ (Set.range (fun r => (hU r).toLp (U r))) at hu
    rw [← hmap] at hu
    obtain ⟨y, hy, hyu⟩ := Submodule.mem_map.mp hu
    refine ⟨y, hy, ?_⟩
    change dist (x : QuotientL2 N) (y : QuotientL2 N) < ε
    change (y : QuotientL2 N) = u at hyu
    rw [hyu]
    exact hd
  refine ⟨HilbertBasis.mk hv hsp, ?_⟩
  intro r
  have h := congrFun (HilbertBasis.coe_mk hv hsp) r
  exact congrArg Subtype.val h

end
end ImbalancedChen.Part3.M001
