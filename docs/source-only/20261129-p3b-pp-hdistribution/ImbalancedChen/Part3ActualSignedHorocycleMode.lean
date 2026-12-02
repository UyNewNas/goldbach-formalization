import ImbalancedChen.Part3ActualParabolicNonzeroRows
import ImbalancedChen.Part3UnitWeightCurveIntegral
import ImbalancedChen.Part3ActualRegularEisensteinQuotient
import ImbalancedChen.Part3ActualNativeHorocycleParameter

/-! Analytic testing against the literal signed nonzero mode of the
actual cusp family. -/
namespace ImbalancedChen.Part3.GeometricCriticalEisenstein20261123

noncomputable section
open Complex Set Filter Topology Matrix MeasureTheory
open scoped MatrixGroups UpperHalfPlane BigOperators
open ActualParabolicNonzeroRows20261123 UnitWeightCurveIntegral20261123
open ActualCharacterCuspExpansion20261110 ActualYoungCriticalCusps20261110
open ActualCompletedCurveMeans20261110 ActualNativeHorocycleParameter20261110
open ActualRegularEisensteinQuotient20261110
open Gamma0GeneralCuspUnitPeriod20261025a NativeCuspComplexPowerFourier20261027
open PowerSeedFourierLaplaceFubini
open PrincipalRealPositiveC20261202 (horizontalPoint)

def testedMode (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (n : ℤ) (y : ℝ) (hy : 0 < y)
    (s : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, fourierPhase n x * cuspFamily N (nativeFrameOrbit N g) s
    (normalizedScaling N (NeZero.pos N) h • horizontalPoint y hy x)

/-- Parameter regularity follows by testing the same meromorphic native
family against three continuous, parameter-independent observation paths. -/
theorem testedMode_regularity (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (n : ℤ)
    (y : ℝ) (hy : 0 < y) :
    MeromorphicOn (testedMode N g h n y hy) ({0,1} : Set ℂ)ᶜ ∧
      ∀ s : ℂ, 1/2 ≤ s.re → s ≠ 1 →
        DifferentiableAt ℂ (testedMode N g h n y hy) s := by
  let Z (x : ℝ) := normalizedScaling N (NeZero.pos N) h • horizontalPoint y hy x
  let U := ({0,1} : Set ℂ)ᶜ
  let a := nativeFrameOrbit N g
  have hZ : Continuous Z := by
    change Continuous (fun x : ℝ =>
      Matrix.SpecialLinearGroup.mapGL ℝ (normalizedScaling N (NeZero.pos N) h) • horizontalPoint y hy x)
    apply (continuous_const_smul _).comp
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (⟨x,y⟩ : ℂ))
    have hxy : (fun x : ℝ => (⟨x,y⟩ : ℂ)) =
        fun x : ℝ => (x : ℂ) + (y : ℂ)*Complex.I := by
      funext x
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [hxy]
    exact Complex.continuous_ofReal.add_const _
  have hw : Continuous (fourierPhase n) := by unfold fourierPhase; fun_prop
  obtain ⟨P,Q,c,d,hP,hQ,_,_,H⟩ := unit_weight_curve_formula Z hZ (fourierPhase n) hw
    (fun x => (fourierPhase_norm n x).le)
  let M (s : ℂ) := (c : ℂ)*curveMean P (cuspFamily N a) s +
      Complex.I*((d : ℂ)*curveMean Q (cuspFamily N a) s) -
      (2+2*Complex.I)*curveMean Z (cuspFamily N a) s
  have equality (s : ℂ) (hs : s ∈ U) : M s = testedMode N g h n y hy s := by
    have h₀ : s ≠ 0 := fun e => hs (e ▸ by simp)
    have h₁ : s ≠ 1 := fun e => hs (e ▸ by simp)
    exact (H (cuspFamily N a s) (native_regular_profile a s h₀ h₁).1).symm
  have eqU : U = ({0} : Set ℂ)ᶜ ∩ ({1} : Set ℂ)ᶜ := by ext x; simp [U]
  have hU : IsOpen U := eqU.symm ▸ isOpen_compl_singleton.inter isOpen_compl_singleton
  have localEq {s : ℂ} (hs : s ∈ U) : M =ᶠ[𝓝 s] testedMode N g h n y hy :=
    (show ∀ᶠ r in 𝓝 s, r ∈ U from hU.mem_nhds hs).mono equality
  have p := native_curve_regularity N a P hP
  have q := native_curve_regularity N a Q hQ
  have z := native_curve_regularity N a Z hZ
  have k (w : ℂ) : MeromorphicOn (fun _ : ℂ => w) U := fun _ _ => analyticAt_const.meromorphicAt
  have G : MeromorphicOn M U := (((k c).fun_mul p.1).fun_add
    ((k Complex.I).fun_mul ((k d).fun_mul q.1))).fun_sub ((k (2+2*Complex.I)).fun_mul z.1)
  refine ⟨fun s hs => (G s hs).congr ((localEq hs).filter_mono nhdsWithin_le_nhds), ?_⟩
  intro s hs h₁
  have h₀ : s ≠ 0 := by intro e; norm_num [e] at hs
  have hUs : s ∈ U := by simpa [U] using And.intro h₀ h₁
  have D : DifferentiableAt ℂ M s := (((p.2 s hs h₁).const_mul (c : ℂ)).add
    (((q.2 s hs h₁).const_mul (d : ℂ)).const_mul Complex.I)).sub
      ((z.2 s hs h₁).const_mul _)
  exact D.congr_of_eventuallyEq (localEq hUs).symm

/-- On the original half-plane the tested mode is the actual absolutely
convergent geometric coefficient times the original K kernel. -/
theorem testedMode_initial (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (n : ℤ) (hn : n ≠ 0)
    (y : ℝ) (hy : 0 < y) (s : ℂ) (hs : 1 < s.re) :
    testedMode N g h n y hy s =
      geometricCoefficient N g h s n * nonzeroKExpression y n s :=
  native_initial_fourier N (NeZero.pos N) g h s hs n hn y hy

end
end ImbalancedChen.Part3.GeometricCriticalEisenstein20261123
