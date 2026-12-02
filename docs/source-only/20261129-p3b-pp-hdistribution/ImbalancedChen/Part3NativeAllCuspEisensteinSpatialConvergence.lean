import ImbalancedChen.Part3NativeAllCuspInitialMajorant

/-! Spatial convergence on the original initial half-plane of the
width-normalized Eisenstein series in every integral cusp frame. -/

noncomputable section
open Set Filter EisensteinSeries Matrix Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups

namespace ImbalancedChen.Part3.NativeAllCuspEisensteinSpatialConvergence20261026b

open NativeAllCuspEisenstein20261026b PrimitiveEisensteinParameterAnalytic
open RealEisensteinSeedConvergence

private theorem complexSeed_spatial_continuous (v : PrimitivePair) (s : ℂ) :
    Continuous (fun z : ℍ => complexSeed z v s) := by
  have hden : Continuous (fun z : ℍ => ‖(v.1 0 : ℂ) * (z : ℂ) + (v.1 1 : ℂ)‖ ^ 2) := by
    fun_prop
  have hne (z : ℍ) : ‖(v.1 0 : ℂ) * (z : ℂ) + (v.1 1 : ℂ)‖ ^ 2 ≠ 0 := by
    intro hz
    have hp := positiveBase_pos z v
    rw [positiveBase, hz, div_zero] at hp
    exact (lt_irrefl 0) hp
  have hb : Continuous (fun z : ℍ => positiveBase z v) :=
    UpperHalfPlane.continuous_im.div hden hne
  have hl := hb.log (fun z => (positiveBase_pos z v).ne')
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp hl))

private theorem nativeRow_tendstoLocallyUniformly (N : ℕ) (g : SL(2, ℤ))
    (s : ℂ) (hs : 1 < s.re) :
    TendstoLocallyUniformly
      (fun F : Finset (AllowedPair N g) => fun z : ℍ => ∑ v ∈ F, complexSeed z v.1 s)
      (fun z : ℍ => ∑' v : AllowedPair N g, complexSeed z v.1 s) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, hstrip⟩ := UpperHalfPlane.subset_verticalStrip_of_isCompact hK
  have hheight : ∃ Y : ℝ, ∀ z ∈ K, z.im ≤ Y := by
    rcases K.eq_empty_or_nonempty with h | h
    · refine ⟨1, ?_⟩
      simp [h]
    · obtain ⟨u, _, hu⟩ := hK.exists_isMaxOn h UpperHalfPlane.continuous_im.continuousOn
      exact ⟨u.im, fun z hz => isMaxOn_iff.mp hu z hz⟩
  obtain ⟨Y, hY⟩ := hheight
  let C := Y ^ s.re * EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(2 * s.re))
  have hM : Summable (fun v : Fin 2 → ℤ => C * ‖v‖ ^ (-(2 * s.re))) :=
    (EisensteinSeries.summable_one_div_norm_rpow (by linarith : 2 < 2 * s.re)).mul_left C
  have hprimitive := hM.subtype (fun v => v ∈ EisensteinSeries.gammaSet 1 1 0)
  have hallowed := hprimitive.subtype (allowedRow N g)
  apply tendstoUniformlyOn_tsum hallowed
  intro v z hz
  rw [norm_complexSeed, positiveBase_rpow_eq_seed]
  exact seed_bound_on_boundedStrip s.re hs A B Y hB v.1.1 z (hstrip hz) (hY z hz)

/-- Continuity in the actual spatial point on the original absolutely
convergent half-plane, retaining the same allowed rows and cusp width. -/
theorem cuspEisenstein_spatial_continuous (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ))
    (s : ℂ) (hs : 1 < s.re) : Continuous (cuspEisenstein N g s) := by
  have hsum : Continuous (fun z : ℍ => ∑' v : AllowedPair N g, complexSeed z v.1 s) := by
    apply (nativeRow_tendstoLocallyUniformly N g s hs).continuous
    apply Eventually.frequently
    exact Eventually.of_forall (fun F => continuous_finsetSum F (fun v _ =>
      complexSeed_spatial_continuous v.1 s))
  have hEq : cuspEisenstein N g s = fun z : ℍ =>
      (1 / 2 : ℂ) * widthFactor N g s * ∑' v : AllowedPair N g, complexSeed z v.1 s :=
    funext (cuspEisenstein_eq_widthFactor_mul N hN g s)
  rw [hEq]
  exact continuous_const.mul hsum

end ImbalancedChen.Part3.NativeAllCuspEisensteinSpatialConvergence20261026b
