import ImbalancedChen.Part3OriginalPoincareFrame
import ImbalancedChen.Part3ActualFrickeQuotientMeasure
import ImbalancedChen.Part3ActualFrickeCuspPhase
import ImbalancedChen.Part3InfinityZeroActualQuotientL2
import ImbalancedChen.Part3OriginalNonzeroCuspOneSource

/-! The original cusp-one vector is compared with the actual zero-cusp vector
by the normalized matrix and the exact translate of the half-open strip. -/

namespace ImbalancedChen.Part3.ActualCuspOneGeometricPairing20261112

noncomputable section
open Set Filter MeasureTheory Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups UpperHalfPlane
open FrickeNormalizer ActualFrickeQuotientMeasure20261026b ActualFrickeCuspPhase20261025a
open Gamma0ActualCuspsSourceOnly Gamma0GeneralCuspUnitPeriod20261025a
open Gamma0QuotientCellPushforward20261025a Gamma0CarrierMeasurableInverse20261025a
open Gamma0QuotientConullTransport20261025a Gamma0EffectiveActionKernel20261024z
open Gamma0EffectiveFiniteUnfolding20261025a Gamma0ComplexL1PoincareUnfolding20261025a
open Gamma0ActualParabolicUnfolding20261025a Gamma0ParabolicCosetRows20261025a
open GammaInfinityTranslationStrip20261025a Gamma0ParabolicEffectiveDecomposition20261025a
open InfinityZeroActualQuotientGeometricAssembly20261026b InfinityZeroActualQuotientL220261026b
open InfinityZeroActualFiniteGeometricAssembly20261026b CompactCuspQuotientGeometricPairing20261025a
open ActualInfinityKloostermanSeed20261025a CompactCuspParabolicL220261025a
open Gamma0CompactGlobalOverlap20261025a NormalizedCuspCompactPoincare20261026b
open ActualContinuousPoincarePairing20261110 P3ActualCuspScalingSourceOnly
open P3Period64NativeReconstructionSourceOnly (e)

private theorem effective_action_eq (N : ℕ) (q : effectiveGamma0 N) (z : UpperHalfPlane) :
    effectiveMatrixAction N q z = q • z := by
  calc
    _ = (QuotientGroup.mk (effectiveRepresentative N q) : effectiveGamma0 N) • z :=
      (effective_smul_mk N _ z).symm
    _ = _ := congrArg (fun r : effectiveGamma0 N => r • z) (effectiveRepresentative_class N q)

private def effectiveFricke (N : ℕ) (q : effectiveGamma0 N) : effectiveGamma0 N :=
  QuotientGroup.mk (frickeGamma0 N (effectiveRepresentative N q))

private theorem effectiveFricke_action (N : ℕ) (hN : 0 < N)
    (q : effectiveGamma0 N) (z : UpperHalfPlane) :
    effectiveMatrixAction N (effectiveFricke N q) z =
      frickeSL N hN • effectiveMatrixAction N q (frickeSL N hN • z) := by
  let g := effectiveRepresentative N q
  have hclass :
      (QuotientGroup.mk (effectiveRepresentative N (effectiveFricke N q)) : effectiveGamma0 N) =
        QuotientGroup.mk (frickeGamma0 N g) := effectiveRepresentative_class N _
  have hW : frickeSL N hN • (frickeSL N hN • z) = z := frickeSL_action_involutive N hN z
  calc
    _ = frickeGamma0 N g • z := same_effective_class_action N _ _ hclass z
    _ = _ := by
      have h := fricke_commute_deck N hN g (frickeSL N hN • z)
      rw [hW] at h
      exact h.symm

private theorem effectiveFricke_involutive (N : ℕ) (hN : 0 < N) :
    Function.Involutive (effectiveFricke N) := by
  intro q
  apply effective_action_faithful N
  intro z
  rw [← effective_action_eq, ← effective_action_eq]
  rw [effectiveFricke_action N hN, effectiveFricke_action N hN]
  have hW (w : UpperHalfPlane) : frickeSL N hN • (frickeSL N hN • w) = w :=
    frickeSL_action_involutive N hN w
  rw [hW, hW]

private theorem normalizedOne_inv_action (N : ℕ) (hN : 0 < N)
    (t : CongruenceSubgroup.Gamma0 N) (ht : (t : SL(2, ℤ)) = ModularGroup.T)
    (z : UpperHalfPlane) :
    (normalizedScaling N hN cuspOneMatrix)⁻¹ • z =
      (-(1 / (N : ℝ))) +ᵥ (frickeSL N hN • (t⁻¹ • z)) := by
  let U := translationSL (N : ℝ)
  have hU (w : UpperHalfPlane) : U • ((-(1 / (N : ℝ))) +ᵥ w) = w := by
    change realTranslation (1 / (N : ℝ)) • (_ +ᵥ w) = w
    rw [realTranslation_smul, ← add_vadd, add_neg_cancel, zero_vadd]
  have hUi (w : UpperHalfPlane) : U⁻¹ • w = (-(1 / (N : ℝ))) +ᵥ w := by
    calc
      _ = U⁻¹ • (U • ((-(1 / (N : ℝ))) +ᵥ w)) := congrArg (fun u => U⁻¹ • u) (hU w).symm
      _ = _ := inv_smul_smul U _
  have hWi (w : UpperHalfPlane) : (frickeSL N hN)⁻¹ • w = frickeSL N hN • w := by
    calc
      _ = (frickeSL N hN)⁻¹ • (frickeSL N hN • (frickeSL N hN • w)) :=
        congrArg (fun u => (frickeSL N hN)⁻¹ • u) (frickeSL_action_involutive N hN w).symm
      _ = _ := inv_smul_smul (frickeSL N hN) _
  have hTi : (integralReal ModularGroup.T)⁻¹ • z = t⁻¹ • z := by
    change (integralReal ModularGroup.T)⁻¹ • z = ((t : SL(2, ℤ))⁻¹) • z
    rw [ht]
    change ((SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T)⁻¹ • z = _
    rw [← map_inv]
    exact integralReal_smul _ _
  rw [original_cuspOneScaling_eq_fricke, _root_.mul_inv_rev, _root_.mul_inv_rev, mul_smul, mul_smul]
  change U⁻¹ • ((frickeSL N hN)⁻¹ • ((integralReal ModularGroup.T)⁻¹ • z)) = _
  rw [hUi, hWi, hTi]

private theorem periodized_shifted_seed (n : ℤ) (φ : ℝ → ℂ) (s : ℝ)
    (z : UpperHalfPlane) :
    (∑' k : ℤ, cuspStripSeed n φ (s +ᵥ translate k z)) =
      _root_.fourier n (s : UnitAddCircle) * fourierRadialSeed n φ z := by
  have hs (k : ℤ) : s +ᵥ translate k z = translate k (s +ᵥ z) := by
    rw [translate_eq_vadd, translate_eq_vadd, ← add_vadd, ← add_vadd, add_comm s (k : ℝ)]
  simp_rw [hs]
  change (∑' k : ℤ, strip.indicator (fourierRadialSeed n φ) (translate k (s +ᵥ z))) = _
  rw [periodic_strip_indicator_tsum _ (fourierRadialSeed_periodic n φ), fourierRadialSeed_translate]

private theorem normalizedOne_trace (N : ℕ) (hN : 0 < N) (n : ℤ) (φ : ℝ → ℂ)
    (hc : HasCompactSupport φ) (hp : tsupport φ ⊆ Ioi (0 : ℝ)) (z : UpperHalfPlane) :
    complexSeedTrace N (physicalFrameSeed N hN cuspOneMatrix n φ) z =
      _root_.fourier n ((-(1 / (N : ℝ)) : ℝ) : UnitAddCircle) *
        parabolicTraceComplex N (fourierRadialSeed n φ) (frickeSL N hN • z) := by
  let σ := normalizedScaling N hN cuspOneMatrix
  let F := physicalFrameSeed N hN cuspOneMatrix n φ
  let w := frickeSL N hN • z
  let s := -(1 / (N : ℝ))
  let t : CongruenceSubgroup.Gamma0 N := ⟨ModularGroup.T, by
    simpa only [zpow_one] using translation_mem_gamma0 N 1⟩
  let L : effectiveGamma0 N ≃ effectiveGamma0 N :=
    Equiv.mulLeft (QuotientGroup.mk t⁻¹ : effectiveGamma0 N)
  let E := L.trans ((effectiveFricke_involutive N hN).toPerm (effectiveFricke N))
  have hL (q : effectiveGamma0 N) :
      effectiveMatrixAction N (L q) z = t⁻¹ • effectiveMatrixAction N q z := by
    change effectiveMatrixAction N ((QuotientGroup.mk t⁻¹ : effectiveGamma0 N) * q) z = _
    rw [effective_action_eq, mul_smul, effective_smul_mk, effective_action_eq]
  have hE (q : effectiveGamma0 N) :
      effectiveMatrixAction N (E q) w = frickeSL N hN • (t⁻¹ • effectiveMatrixAction N q z) := by
    change effectiveMatrixAction N (effectiveFricke N (L q)) (frickeSL N hN • z) = _
    rw [effectiveFricke_action N hN]
    have hw : frickeSL N hN • (frickeSL N hN • z) = z := frickeSL_action_involutive N hN z
    rw [hw, hL]
  have hterm (q : effectiveGamma0 N) :
      F (effectiveMatrixAction N q z) =
        cuspStripSeed n φ (s +ᵥ effectiveMatrixAction N (E q) w) := by
    change cuspStripSeed n φ (σ⁻¹ • effectiveMatrixAction N q z) = _
    rw [normalizedOne_inv_action N hN t rfl, hE]
  have hσ : Continuous (fun u : UpperHalfPlane => σ • u) := by
    change Continuous (fun u : UpperHalfPlane => SpecialLinearGroup.toGL σ • u)
    exact continuous_const_smul _
  have hK := (cuspSupportK_isCompact φ hc hp).image hσ
  have hF : Function.support F ⊆ (fun u : UpperHalfPlane => σ • u) '' cuspSupportK φ := by
    intro u hu
    have hsupp : σ⁻¹ • u ∈ Function.support (cuspStripSeed n φ) := hu
    exact ⟨σ⁻¹ • u, cuspStripSeed_support_subset n φ hsupp, smul_inv_smul σ u⟩
  obtain ⟨M, _, hfinite⟩ := compact_seed_uniform_finite_support N F hK hF
  obtain ⟨S, _, hzero⟩ := hfinite z
  have hsum : Summable (fun q : effectiveGamma0 N => F (effectiveMatrixAction N q z)) :=
    summable_of_ne_finset_zero (s := S) hzero
  let G := fun q : effectiveGamma0 N => cuspStripSeed n φ (s +ᵥ effectiveMatrixAction N q w)
  have hsG : Summable G := E.summable_iff.mp (hsum.congr hterm)
  have hP (p : GammaInfinityCosets N × ℤ) :
      G (parabolicEffectiveEquiv N p) =
        cuspStripSeed n φ (s +ᵥ translate p.2 (parabolicRepresentative N p.1 • w)) := by
    rcases p with ⟨q,k⟩
    change cuspStripSeed n φ (s +ᵥ effectiveMatrixAction N (parabolicEffectiveEquiv N (q,k)) w) = _
    rw [parabolicPair_action]
  have hsP : Summable (fun p : GammaInfinityCosets N × ℤ =>
      cuspStripSeed n φ (s +ᵥ translate p.2 (parabolicRepresentative N p.1 • w))) :=
    ((parabolicEffectiveEquiv N).summable_iff.mpr hsG).congr hP
  change (∑' q : effectiveGamma0 N, F (effectiveMatrixAction N q z)) =
    _root_.fourier n (s : UnitAddCircle) *
      (∑' q : GammaInfinityCosets N, fourierRadialSeed n φ (parabolicRepresentative N q • w))
  calc
    _ = ∑' q : effectiveGamma0 N, G (E q) := tsum_congr hterm
    _ = ∑' q : effectiveGamma0 N, G q := E.tsum_eq G
    _ = ∑' p : GammaInfinityCosets N × ℤ, G (parabolicEffectiveEquiv N p) :=
      ((parabolicEffectiveEquiv N).tsum_eq G).symm
    _ = ∑' p : GammaInfinityCosets N × ℤ,
        cuspStripSeed n φ (s +ᵥ translate p.2 (parabolicRepresentative N p.1 • w)) := tsum_congr hP
    _ = ∑' q : GammaInfinityCosets N, ∑' k : ℤ,
        cuspStripSeed n φ (s +ᵥ translate k (parabolicRepresentative N q • w)) := hsP.tsum_prod
    _ = _ := by simp_rw [periodized_shifted_seed, tsum_mul_left]

/-- The actual original cusp-one vector on the canonical measured quotient. -/
theorem one_zero_vector_ae (N : ℕ) [NeZero N] (n : ℤ) (φ : ℝ → ℂ)
    (hc : HasCompactSupport φ) (hp : tsupport φ ⊆ Ioi (0 : ℝ)) :
    originalPoincare N true n φ =ᵐ[carrierPushforward N]
      (fun q => _root_.fourier n ((-(1 / (N : ℝ)) : ℝ) : UnitAddCircle) *
        zeroCuspPoincare N (NeZero.pos N) n φ hc hp q) := by
  filter_upwards [reducedProjection_range_ae N] with q hq
  obtain ⟨z, rfl⟩ := hq
  change complexPoincare N (physicalFrameSeed N (NeZero.pos N) cuspOneMatrix n φ) (reducedProjection N z) =
    _root_.fourier n ((-(1 / (N : ℝ)) : ℝ) : UnitAddCircle) *
      zeroCuspPoincare N (NeZero.pos N) n φ hc hp (reducedProjection N z)
  rw [complexPoincare_projection, zeroCuspPoincare_projection, normalizedOne_trace N _ n φ hc hp]
  rw [zeroChartTrace, zeroSL_eq_frickeSL, actualCompactPoincare_eq_parabolicTrace]

private theorem conjugate_shift (N : ℕ) (n : ℤ) :
    star (_root_.fourier n ((-(1 / (N : ℝ)) : ℝ) : UnitAddCircle)) = e ((n : ℝ) / (N : ℝ)) := by
  rw [Complex.star_def, ← _root_.fourier_neg, _root_.fourier_coe_apply]
  unfold e
  push_cast
  congr 1
  ring

theorem one_zero_pair (N : ℕ) [NeZero N] (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hp : tsupport φ ⊆ Ioi (0 : ℝ))
    (F : Gamma0OrbitSpace N → ℂ) (hF : MemLp F 2 (carrierPushforward N)) :
    (∫ q, star (originalPoincare N true n φ q) * F q ∂carrierPushforward N) =
      e ((n : ℝ) / (N : ℝ)) *
        ∫ q, star (zeroCuspPoincare N (NeZero.pos N) n φ hc hp q) * F q ∂carrierPushforward N := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [one_zero_vector_ae N n φ hc hp] with q hq
  rw [hq, star_mul, conjugate_shift]
  ring

end
end ImbalancedChen.Part3.ActualCuspOneGeometricPairing20261112
