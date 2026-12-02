import ImbalancedChen.Part3GammaInjectiveRegionMeasure
import ImbalancedChen.Part3Gamma0GeneralCuspUnitPeriod
import ImbalancedChen.Part3ActualHighStripChartMeasure
import Mathlib.MeasureTheory.Group.Action

/-! The original normalized cusp frame and its exact high-tail pushforward
under the actual level-N quotient projection. -/

noncomputable section
open Set MeasureTheory Matrix Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups ENNReal
open ImbalancedChen.Part3.Gamma0QuotientCellPushforward20261025a
open ImbalancedChen.Part3.Gamma0GeneralCuspWidth20261025a
open ImbalancedChen.Part3.Gamma0GeneralCuspUnitPeriod20261025a
open ImbalancedChen.Part3.ActualCuspStripCutoff20261025a

namespace ImbalancedChen.Part3.NormalizedCuspCompactQuotientLp20261026b

/-- The actual normalized scaling acting on the upper half-plane. -/
def frameAction (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (z : ℍ) : ℍ :=
  normalizedScaling N hN g • z

theorem frameAction_measurableEmbedding (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) :
    MeasurableEmbedding (frameAction N hN g) :=
  measurableEmbedding_const_smul (α := ℍ) (mapGL ℝ (normalizedScaling N hN g))

theorem frameAction_restrict_measurePreserving (N : ℕ) (hN : 0 < N)
    (g : SL(2, ℤ)) (A : Set ℍ) :
    MeasurePreserving (frameAction N hN g) (volume.restrict A)
      (volume.restrict (frameAction N hN g '' A)) := by
  have h : MeasurePreserving (frameAction N hN g) volume volume :=
    measurePreserving_smul (mapGL ℝ (normalizedScaling N hN g)) volume
  exact h.restrict_image_emb (frameAction_measurableEmbedding N hN g) A

end ImbalancedChen.Part3.NormalizedCuspCompactQuotientLp20261026b

namespace ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b

open NormalizedCuspCompactQuotientLp20261026b
open GammaInjectiveRegionMeasure20261026b

private theorem widthDiagonal_im (w : ℕ) (hw : 0 < w) (z : ℍ) :
    (widthDiagonal w hw • z).im = (w : ℝ) * z.im := by
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  change (mapGL ℝ (widthDiagonal w hw) • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  have hd : UpperHalfPlane.denom (mapGL ℝ (widthDiagonal w hw)) z =
      (Real.sqrt (w : ℝ) : ℂ)⁻¹ := by
    change (((widthDiagonal w hw) 1 0 : ℝ) : ℂ) * (z : ℂ) +
      (((widthDiagonal w hw) 1 1 : ℝ) : ℂ) = _
    simp [widthDiagonal]
  rw [hd, Complex.normSq_inv, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hwR.le,
    SpecialLinearGroup.det_mapGL]
  simp [div_eq_mul_inv, mul_comm]

private theorem integral_im_mul_le_one (g : SL(2, ℤ)) (hc : g 1 0 ≠ 0) (z : ℍ) :
    (g • z).im * z.im ≤ 1 := by
  let G := SpecialLinearGroup.mapGL ℝ g
  have hcint : (1 : ℤ) ≤ (g 1 0)^2 := by
    have hp : (0 : ℤ) < (g 1 0)^2 := sq_pos_of_ne_zero hc
    omega
  have hcr : (1 : ℝ) ≤ (g 1 0 : ℝ)^2 := by exact_mod_cast hcint
  have hden : ((g 1 0 : ℝ) * z.im)^2 ≤ Complex.normSq (UpperHalfPlane.denom G z) := by
    simpa [G] using UpperHalfPlane.c_mul_im_sq_le_normSq_denom G z
  have hysq : z.im^2 ≤ Complex.normSq (UpperHalfPlane.denom G z) := by
    nlinarith [mul_le_mul_of_nonneg_right hcr (sq_nonneg z.im)]
  have hdenpos := UpperHalfPlane.normSq_denom_pos G z.im_ne_zero
  have him : (g • z).im = z.im / Complex.normSq (UpperHalfPlane.denom G z) := by
    change (G • z).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    simp only [G, SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul]
  have heq := (eq_div_iff hdenpos.ne').mp him
  have hsq := (mul_le_mul_of_nonneg_left hysq (g • z).im_pos.le).trans_eq heq
  apply (mul_le_mul_iff_of_pos_right z.im_pos).mp
  simpa only [pow_two, mul_assoc, one_mul] using hsq

private theorem normalized_high_frame_eq (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ))
    {Y : ℝ} (hY : 1 < Y) {z w : ℍ}
    (hz : z ∈ highWidthStrip 1 Y) (hw : w ∈ highWidthStrip 1 Y)
    (δ : CongruenceSubgroup.Gamma0 N)
    (hδ : (δ : SL(2, ℤ)) • frameAction N hN g z = frameAction N hN g w) :
    z = w := by
  let D := widthDiagonal (cuspWidth N g) (cuspWidth_pos N hN g)
  let d : SL(2, ℤ) := g⁻¹ * (δ : SL(2, ℤ)) * g
  have hframe (u : ℍ) : frameAction N hN g u = g • (D • u) := by
    unfold frameAction normalizedScaling
    rw [mul_smul, integralReal_smul]
  have hd : d • (D • z) = D • w := by
    have h := hδ
    simp only [hframe] at h
    dsimp only [d]
    rw [mul_smul, mul_smul, h, inv_smul_smul]
  have hwidth : (1 : ℝ) ≤ cuspWidth N g := by exact_mod_cast cuspWidth_pos N hN g
  have hheight (u : ℍ) (hu : Y ≤ u.im) : 1 < (D • u).im := by
    change 1 < (widthDiagonal (cuspWidth N g) (cuspWidth_pos N hN g) • u).im
    rw [widthDiagonal_im]
    exact (hY.trans_le hu).trans_le (le_mul_of_one_le_left u.im_pos.le hwidth)
  have hfix : FixesIntegralCusp g (δ : SL(2, ℤ)) := by
    change d 1 0 = 0
    by_contra hne
    have hbound := integral_im_mul_le_one d hne (D • z)
    rw [hd] at hbound
    have hz1 := hheight z hz.2
    have hw1 := hheight w hw.2
    have hprod : 1 < (D • w).im * (D • z).im :=
      hw1.trans (by simpa only [mul_one] using
        mul_lt_mul_of_pos_left hz1 (D • w).im_pos)
    exact hbound.not_gt hprod
  obtain ⟨k, hk⟩ := normalized_stabilizer_real_action N hN g δ hfix
  have hmove : frameAction N hN g ((k : ℝ) +ᵥ z) = frameAction N hN g w :=
    (hk z).symm.trans hδ
  have htrans := (frameAction_measurableEmbedding N hN g).injective hmove
  have hre := congrArg UpperHalfPlane.re htrans
  rw [real_vadd_re] at hre
  have hlo : (-1 : ℝ) < (k : ℝ) := by linarith [hz.1.2, hw.1.1]
  have hhi : (k : ℝ) < 1 := by linarith [hz.1.1, hw.1.2]
  have hloZ : (-1 : ℤ) < k := by exact_mod_cast hlo
  have hhiZ : k < 1 := by exact_mod_cast hhi
  have hk0 : k = 0 := by omega
  simpa only [hk0, Int.cast_zero, zero_vadd] using htrans

def normalizedPhysicalHighStrip (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (Y : ℝ) :
    Set ℍ :=
  frameAction N hN g '' highWidthStrip 1 Y

theorem normalizedPhysicalHighStrip_measurable (N : ℕ) (hN : 0 < N)
    (g : SL(2, ℤ)) (Y : ℝ) :
    MeasurableSet (normalizedPhysicalHighStrip N hN g Y) := by
  apply (frameAction_measurableEmbedding N hN g).measurableSet_image.mpr
  exact (UpperHalfPlane.continuous_re.measurable measurableSet_Ico).inter
    (UpperHalfPlane.continuous_im.measurable measurableSet_Ici)

theorem normalizedPhysicalHighStrip_orbit_injective (N : ℕ) (hN : 0 < N)
    (g : SL(2, ℤ)) {Y : ℝ} (hY : 1 < Y) :
    Set.InjOn (orbitProjection N) (normalizedPhysicalHighStrip N hN g Y) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
  have horbit :
      MulAction.orbitRel (CongruenceSubgroup.Gamma0 N) ℍ
        (frameAction N hN g w) (frameAction N hN g z) := Quotient.exact he.symm
  obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.mp horbit
  exact congrArg (frameAction N hN g) (normalized_high_frame_eq N hN g hY hz hw δ hδ)

def normalizedQuotientHighTail (N : ℕ) [NeZero N] (hN : 0 < N) (g : SL(2, ℤ)) (Y : ℝ) :
    Set (Gamma0OrbitSpace N) :=
  quotientInjectiveRegion N (normalizedPhysicalHighStrip N hN g Y)

theorem normalizedQuotientHighTail_measurable (N : ℕ) [NeZero N] (hN : 0 < N)
    (g : SL(2, ℤ)) (Y : ℝ) :
    MeasurableSet (normalizedQuotientHighTail N hN g Y) :=
  quotientInjectiveRegion_measurable N (normalizedPhysicalHighStrip_measurable N hN g Y)

def normalizedCuspQuotientMap (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) (z : ℍ) :
    Gamma0OrbitSpace N :=
  orbitProjection N (frameAction N hN g z)

theorem normalizedCuspQuotientMap_measurable (N : ℕ) (hN : 0 < N) (g : SL(2, ℤ)) :
    Measurable (normalizedCuspQuotientMap N hN g) :=
  (orbitProjection_measurable N).comp (frameAction_measurableEmbedding N hN g).measurable

theorem normalized_high_cusp_map_measure (N : ℕ) [NeZero N] (hN : 0 < N)
    (g : SL(2, ℤ)) {Y : ℝ} (hY : 1 < Y) :
    ((volume : Measure ℍ).restrict (highWidthStrip 1 Y)).map (normalizedCuspQuotientMap N hN g) =
      (carrierPushforward N).restrict (normalizedQuotientHighTail N hN g Y) := by
  change ((volume : Measure ℍ).restrict (highWidthStrip 1 Y)).map
    (orbitProjection N ∘ frameAction N hN g) = _
  rw [← Measure.map_map (orbitProjection_measurable N)
    (frameAction_measurableEmbedding N hN g).measurable,
    (frameAction_restrict_measurePreserving N hN g (highWidthStrip 1 Y)).map_eq]
  exact quotient_injective_region_map_measure N
    (normalizedPhysicalHighStrip_measurable N hN g Y)
    (normalizedPhysicalHighStrip_orbit_injective N hN g hY)

/-- The exact width-one closed high-stripe quotient transport. -/
theorem normalizedHighCusp_measurePreserving (N : ℕ) [NeZero N] (hN : 0 < N)
    (g : SL(2, ℤ)) {Y : ℝ} (hY : 1 < Y) :
    MeasurePreserving (normalizedCuspQuotientMap N hN g)
      ((volume : Measure ℍ).restrict (highWidthStrip 1 Y))
      ((carrierPushforward N).restrict (normalizedQuotientHighTail N hN g Y)) :=
  ⟨normalizedCuspQuotientMap_measurable N hN g, normalized_high_cusp_map_measure N hN g hY⟩

end ImbalancedChen.Part3.NormalizedCuspHighTailMeasure20261026b
