import ImbalancedChen.Part3ActualHighStripNativeCylinderInverse
import ImbalancedChen.Part3NormalizedCuspHighTailMeasure
import ImbalancedChen.Part3ActualFrameL2Fourier

/-! The native cylinder pullback of the actual normalized quotient high cusp. -/

namespace ImbalancedChen.Part3.NormalizedCuspCylinderL220261026b

noncomputable section
open Set MeasureTheory Filter Matrix
open scoped UpperHalfPlane MatrixGroups ENNReal
open Gamma0QuotientCellPushforward20261025a
open CuspCylinderMeasure20261024z
open ActualHighStripNativeCylinderMeasure20261026b
open ActualHighStripCylinderL2Equivalence20261026b
open NormalizedCuspHighTailMeasure20261026b
open NormalizedCuspCompactQuotientLp20261026b
open NormalizedCuspCompactFourierFubini20261026b
open ActualCompactBruhatKernel20261025a (horizontalPoint)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The original native cylinder direction of the normalized high-cusp chart. -/
theorem normalizedCuspCylinderMeasurePreserving (N : ℕ) [NeZero N]
    (hN : 0 < N) (g : SL(2, ℤ)) {Y : ℝ} (hY : 1 < Y) :
    MeasurePreserving (normalizedCuspQuotientMap N hN g ∘ nativeCylinderPoint)
      (cylinderMeasure.restrict (closedCylinderTail Y))
      ((carrierPushforward N).restrict (normalizedQuotientHighTail N hN g Y)) :=
  (normalizedHighCusp_measurePreserving N hN g hY).comp
    (nativeCylinderPoint_measurePreserving Y)

private theorem normalizedCuspCylinder_memLp (N : ℕ) [NeZero N] (hN : 0 < N)
    (g : SL(2, ℤ)) {Y : ℝ} (hY : 1 < Y) (f : Lp ℂ 2 (carrierPushforward N)) :
    MemLp (fun p => f (normalizedCuspQuotientMap N hN g (nativeCylinderPoint p))) 2
      (cylinderMeasure.restrict (closedCylinderTail Y)) :=
  ((Lp.memLp f).mono_measure Measure.restrict_le_self).comp_measurePreserving
    (normalizedCuspCylinderMeasurePreserving N hN g hY)

def normalizedCuspCylinder (N : ℕ) [NeZero N] (hN : 0 < N) (g : SL(2, ℤ))
    {Y : ℝ} (hY : 1 < Y) (f : Lp ℂ 2 (carrierPushforward N)) : CylinderTailL2 Y :=
  (normalizedCuspCylinder_memLp N hN g hY f).toLp _

theorem normalizedCuspCylinder_ae (N : ℕ) [NeZero N] (hN : 0 < N)
    (g : SL(2, ℤ)) {Y : ℝ} (hY : 1 < Y) (f : Lp ℂ 2 (carrierPushforward N)) :
    ∀ᵐ p ∂cylinderMeasure.restrict (closedCylinderTail Y),
      normalizedCuspCylinder N hN g hY f p =
        f (normalizedCuspQuotientMap N hN g (nativeCylinderPoint p)) :=
  (normalizedCuspCylinder_memLp N hN g hY f).coeFn_toLp

private theorem nativeCylinderPoint_coe {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (y : PositiveHeight) :
    nativeCylinderPoint ((x : UnitAddCircle), y) = horizontalPoint y y.property x := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change ((AddCircle.equivIco (1 : ℝ) 0 (x : UnitAddCircle) :
      Ico (0 : ℝ) (0 + 1)) : ℝ) = x
    have hx' : x ∈ Ico (0 : ℝ) (0 + 1) := by simpa only [zero_add] using hx
    exact congrArg Subtype.val (AddCircle.equivIco_coe_eq hx')
  · rfl

/-- Every raw circle coefficient is the same physical Fourier integral. -/
theorem normalized_circle_coefficient_eq_frameFourier (N : ℕ) (hN : 0 < N)
    (g : SL(2, ℤ)) (F : Gamma0OrbitSpace N → ℂ) (m : ℤ) (y : PositiveHeight) :
    _root_.fourierCoeff (fun x : UnitAddCircle =>
      F (normalizedCuspQuotientMap N hN g (nativeCylinderPoint (x, y)))) m =
      frameFourier N hN g F m (y : ℝ) := by
  let G : UnitAddCircle → ℂ := fun x =>
    _root_.fourier (-m) x * F (normalizedCuspQuotientMap N hN g (nativeCylinderPoint (x, y)))
  change (∫ x : UnitAddCircle, G x ∂AddCircle.haarAddCircle) = _
  rw [circleHaar_eq_volume, frameFourier_positive_height N hN g F m y.property]
  calc
    _ = ∫ x in Ioc (0 : ℝ) 1, G (x : UnitAddCircle) := by
      simpa only [zero_add] using (AddCircle.integral_preimage (1 : ℝ) (0 : ℝ) G).symm
    _ = ∫ x in Ico (0 : ℝ) 1, G (x : UnitAddCircle) := integral_Ico_eq_integral_Ioc.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
      simp only [G, nativeCylinderPoint_coe hx y, normalizedCuspQuotientMap, frameAction]

/-- For the actual quotient vector, a common height-AE set has all the exact
frame Fourier coefficients, with square-integrable circle slices. -/
theorem normalizedCuspCylinder_all_coefficients (N : ℕ) [NeZero N] (hN : 0 < N)
    (g : SL(2, ℤ)) {Y : ℝ} (hY : 1 < Y) (f : Lp ℂ 2 (carrierPushforward N)) :
    ∀ᵐ y ∂heightMeasure.restrict {y : PositiveHeight | Y ≤ (y : ℝ)},
      MemLp (fun x : UnitAddCircle => normalizedCuspCylinder N hN g hY f (x, y))
        2 AddCircle.haarAddCircle ∧
      ∀ m : ℤ, _root_.fourierCoeff
          (fun x : UnitAddCircle => normalizedCuspCylinder N hN g hY f (x, y)) m =
        frameFourier N hN g f m (y : ℝ) := by
  let U := normalizedCuspCylinder N hN g hY f
  let ν := heightMeasure.restrict {y : PositiveHeight | Y ≤ (y : ℝ)}
  have hprod : cylinderMeasure.restrict (closedCylinderTail Y) =
      AddCircle.haarAddCircle.prod ν := by
    have htail : closedCylinderTail Y =
        (univ : Set UnitAddCircle) ×ˢ {y : PositiveHeight | Y ≤ (y : ℝ)} := by
      ext p
      simp [closedCylinderTail]
    rw [cylinderMeasure, htail, ← Measure.prod_restrict, Measure.restrict_univ]
  have hsquare : Integrable (fun p : CuspCylinder => ‖U p‖ ^ 2)
      (AddCircle.haarAddCircle.prod ν) := by
    rw [← hprod]
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  have hae : ∀ᵐ p ∂AddCircle.haarAddCircle.prod ν,
      U p = f (normalizedCuspQuotientMap N hN g (nativeCylinderPoint p)) :=
    (congrArg (fun μ : Measure CuspCylinder => ∀ᵐ p ∂μ,
      U p = f (normalizedCuspQuotientMap N hN g (nativeCylinderPoint p))) hprod).mp
      (normalizedCuspCylinder_ae N hN g hY f)
  have hswap : ∀ᵐ p : PositiveHeight × UnitAddCircle ∂ν.prod AddCircle.haarAddCircle,
      U (p.2, p.1) = f (normalizedCuspQuotientMap N hN g (nativeCylinderPoint (p.2, p.1))) :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae
  have hsections := Measure.ae_ae_of_ae_prod hswap
  filter_upwards [hsquare.prod_left_ae, hsections] with y hy hsec
  refine ⟨(memLp_two_iff_integrable_sq_norm
    ((Lp.stronglyMeasurable U).comp_measurable measurable_prodMk_right).aestronglyMeasurable).mpr hy,
      ?_⟩
  intro m
  rw [congrFun (_root_.fourierCoeff_congr_ae hsec) m]
  exact normalized_circle_coefficient_eq_frameFourier N hN g f m y

end
end ImbalancedChen.Part3.NormalizedCuspCylinderL220261026b
