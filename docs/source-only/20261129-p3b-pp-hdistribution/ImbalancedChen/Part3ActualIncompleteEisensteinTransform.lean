import ImbalancedChen.Part3ActualCompactZeroPairing
import ImbalancedChen.Part3ActualRegularEisensteinQuotient
import ImbalancedChen.Part3ActualCriticalScatteringEntry

/-! The actual compact zero-mode transform against the same continued
normalized Eisenstein function on the regular half-plane. -/
namespace ImbalancedChen.Part3.ActualIncompleteEisensteinTransform20261110

noncomputable section
open Set Filter Topology MeasureTheory Complex Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane BigOperators Classical
open ActualRegularEisensteinQuotient20261110 ActualCriticalScatteringEntry20261110
open ActualCharacterCuspExpansion20261110 ActualYoungCriticalCusps20261110
open Gamma0QuotientCellPushforward20261025a
open NormalizedCuspCompactFourierFubini20261026b ActualInfinityCuspAnnihilator20261026b

private theorem zeroth {N : ℕ} [NeZero N] (g h : SL(2,ℤ))
    (s : ℂ) (hs : 1/2 ≤ s.re) (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) (y : ℝ) (hy : 0 < y) :
    frameFourier N (NeZero.pos N) h (descended (nativeFrameOrbit N g) s hs₀ hs₁) 0 y =
      ActualParabolicScatteringRows20261110.incoming N g h s y + continuedEntry N (NeZero.pos N) g h s*(y : ℂ)^(1-s) := by
  rw [frameFourier_positive_height _ _ _ _ _ hy,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simpa only [neg_zero,fourier_zero,one_mul,descended_projection,
    ActualCompactBruhatKernel20261025a.horizontalPoint,
    PrincipalRealPositiveC20261202.horizontalPoint] using actual_constant_term N (NeZero.pos N) g h s hs hs₁ y hy

/-- Physical pairing of every sharp compact zero-mode generator against
a true normalized incoming state, over the full regular closed half-plane. -/
theorem physical_zero_transform (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (ψ : HeightSeed)
    (s : ℂ) (hs : 1/2 ≤ s.re) (hs₁ : s ≠ 1) :
    let hs₀ : s ≠ 0 := by intro e; norm_num [e] at hs
    let U := descended (nativeFrameOrbit N g) s hs₀ hs₁
    Integrable (fun u => star (zeroPoincare N h ψ u)*U u) (carrierPushforward N) ∧
    (∫ u,star (zeroPoincare N h ψ u)*U u ∂carrierPushforward N) =
      (if nativeFrameOrbit N h = nativeFrameOrbit N g then moment ψ s else 0) +
        continuedEntry N (NeZero.pos N) g h s*moment ψ (1-s) := by
  classical
  let hs₀ : s ≠ 0 := by intro e; norm_num [e] at hs
  let U := descended (nativeFrameOrbit N g) s hs₀ hs₁
  obtain ⟨H,J⟩ := compact_pair h ψ U (native_regular_profile (nativeFrameOrbit N g) s hs₀ hs₁).1
  refine ⟨H,J.trans ?_⟩
  let c := continuedEntry N (NeZero.pos N) g h s
  let M := fun (v : ℂ) (y : ℝ) => ((y⁻¹)^2 : ℝ) • (star (ψ.toFun y)*(y : ℂ)^v)
  let b : ℂ := if nativeFrameOrbit N h = nativeFrameOrbit N g then 1 else 0
  have gram : (∫ y in Ioi (0 : ℝ), ((y⁻¹)^2 : ℝ) • (star (ψ.toFun y)*frameFourier N (NeZero.pos N) h U 0 y)) =
      ∫ y in Ioi (0 : ℝ), b*M s y+c*M (1-s) y := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    change ((y⁻¹)^2 : ℝ) • (star (ψ.toFun y)*frameFourier N (NeZero.pos N) h U 0 y) =
      b*M s y+c*M (1-s) y
    rw [show frameFourier N _ h U 0 y = _ from zeroth g h s hs hs₀ hs₁ y hy]
    by_cases e : nativeFrameOrbit N h = nativeFrameOrbit N g <;>
      simp [b,c,M,ActualParabolicScatteringRows20261110.incoming,e,Complex.real_smul] <;> ring
  rw [gram,integral_add ((moment_integrable ψ s).const_mul b) ((moment_integrable ψ (1-s)).const_mul c),
    integral_const_mul,integral_const_mul]
  by_cases e : nativeFrameOrbit N h = nativeFrameOrbit N g <;> simp [b,c,moment,e]

end
end ImbalancedChen.Part3.ActualIncompleteEisensteinTransform20261110
