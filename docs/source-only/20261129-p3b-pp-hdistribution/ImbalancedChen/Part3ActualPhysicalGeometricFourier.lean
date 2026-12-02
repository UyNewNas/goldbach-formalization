import ImbalancedChen.Part3ActualSignedGeometricContinuation

/-! The continued geometric coefficient gives the signed physical Fourier
mode at every positive observation height on the critical line. -/
namespace ImbalancedChen.Part3.GeometricCriticalEisenstein20261123

noncomputable section
open Complex Set Filter Topology MeasureTheory
open scoped MatrixGroups UpperHalfPlane
open ActualParabolicNonzeroRows20261123 ActualCriticalCuspEvaluation20261110
open NativeCuspComplexPowerFourier20261027

/-- The original initial germ determines the same physical horocycle
coefficient at all positive heights, including heights at which the K
kernel vanishes. -/
theorem continuedAt_physical_mode (N : ℕ) [NeZero N] (g h : SL(2,ℤ))
    (n : ℤ) (hn : n ≠ 0) (t : ℝ) (y : ℝ) (hy : 0 < y) :
    testedMode N g h n y hy (criticalPoint t) =
      continuedAt N g h n hn t (criticalPoint t) * nonzeroKExpression y n (criticalPoint t) := by
  let U := ({0,1} : Set ℂ)ᶜ
  let F (s : ℂ) := testedMode N g h n y hy s -
    continuedAt N g h n hn t s * nonzeroKExpression y n s
  have A := testedMode_regularity N g h n y hy
  have B := continuedAt_regular N g h n hn t
  have K := analyticOnNhd_univ_iff_differentiable.mpr (kernel_entire hn hy)
  have HM : MeromorphicOn (nonzeroKExpression y n) U := fun s _ => (K s (mem_univ s)).meromorphicAt
  have MF : MeromorphicOn F U := A.1.fun_sub (B.1.fun_mul HM)
  have hU : IsPreconnected U :=
    (Set.Countable.isConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex] : 1 < Module.rank ℝ ℂ)
      ((Set.finite_singleton (1 : ℂ)).insert 0).countable).isPreconnected
  have h₂ : (2 : ℂ) ∈ U := by norm_num [U]
  have hR : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have Z : F =ᶠ[𝓝 (2 : ℂ)] (fun _ => 0) := by
    filter_upwards [hR, continuedAt_initial_germ N g h n hn t] with s hs hg
    change testedMode N g h n y hy s - continuedAt N g h n hn t s * nonzeroKExpression y n s = 0
    rw [testedMode_initial N g h n hn y hy s hs, hg, sub_self]
  have O₂ : meromorphicOrderAt F (2 : ℂ) = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (Z.filter_mono nhdsWithin_le_nhds)
  have re : (criticalPoint t).re = 1/2 := by norm_num [criticalPoint, Complex.mul_re]
  have h₀ : criticalPoint t ≠ 0 := by
    intro e
    norm_num [e] at re
  have h₁ : criticalPoint t ≠ 1 := by
    intro e
    norm_num [e] at re
  have ht : criticalPoint t ∈ U := by simpa [U] using And.intro h₀ h₁
  have O : meromorphicOrderAt F (criticalPoint t) = ⊤ := by
    by_contra neTop
    exact (MF.meromorphicOrderAt_ne_top_of_isPreconnected hU ht h₂ neTop) O₂
  have D : ContinuousAt F (criticalPoint t) :=
    ((A.2 _ re.ge h₁).sub (B.2.mul (kernel_entire hn hy (criticalPoint t)))).continuousAt
  have Zt : F =ᶠ[𝓝[≠] (criticalPoint t)] (fun _ => 0) :=
    meromorphicOrderAt_eq_top_iff.mp O
  have J : Tendsto F (𝓝[≠] (criticalPoint t)) (𝓝 0) :=
    tendsto_const_nhds.congr' Zt.symm
  exact sub_eq_zero.mp (tendsto_nhds_unique (D.tendsto.mono_left nhdsWithin_le_nhds) J)

end
end ImbalancedChen.Part3.GeometricCriticalEisenstein20261123
