import ImbalancedChen.F043V4AtlasSkeleton
import ImbalancedChen.P5AllGroupHBLogNormalization

/-!
F043.11.rev1. SOURCE CANDIDATE.
Use the original group-log normalizer on an existing Family, and
restore the exact finite same-rho functional on full right-closed
rectangles (INCLUDING unit coordinates).  The HB weights are outside
the differentiated geometric amplitude.  No retained-frequency
estimate or PP conclusion is claimed.
-/
namespace ImbalancedChen.P5Z.F043V4RectangleFourier
noncomputable section
open Classical MeasureTheory
open scoped BigOperators
open ImbalancedChen
open AdmissibleAllRankIntegerGeometricFamily
open ExistingIndependentFamilyLogNormalization
open LicensedOriginalIntegerProfile
open AllGroupHBLogNormalization
open ImbalancedChen.P5ActualUpperPairHBLogTransport (wordLog wordLog_ofFn)
open ActualAllRankOccurrenceFourierBridge
open ActualEuclideanPhysicalFourier
open OrderedFactorTupleRectangleReindex
open HBRightClosedDyadicRoles (Block)
open P4BUpperPairOrderedRowGeometry (blockScales)
open ActualHBPostModulusLogCutoff (hbSlots completeProduct)
open ActualRoughHeathBrownWords (Role)
open P4BOriginalHighRankComplementBlocks (fibre)
open F043V4AtlasRowDictionary (rectangle_chart_integer)
open ImbalancedChen.PrimeProducts.MellinInsertion20261028

/-- The existing smooth normalization divides by the ORIGINAL
group products' logarithms, never by individual occurrence logs.
Totalized unit logarithms are included. -/
theorem normalized_group_integer {kStar t : ℕ} (F : Family kStar)
    (N : ℕ) (k : Fin (kStar+1)) (own : Fin t → Fin k.val)
    (y : Fin t → ℕ) :
    (normalizeExistingFamily F).ambient N k (fun j => (integerGroupProduct own y j:ℝ)) =
      F.ambient N k (fun j => (integerGroupProduct own y j:ℝ)) /
        wordLog (List.ofFn (integerGroupProduct own y)) := by
  rw [wordLog_ofFn]
  exact normalized_existing_integer F N k (integerGroupProduct own y)

theorem normalized_list_integer {kStar : ℕ} (F : Family kStar)
    (N : ℕ) (k : Fin (kStar+1)) (u : Fin k.val → ℕ) :
    listExtension (normalizedLicence (licence F N k)) (List.ofFn u) =
      (normalizeExistingFamily F).ambient N k (fun j => (u j:ℝ)) := by
  rw [normalized_listExtension,listExtension_ofFn,wordLog_ofFn,
    normalized_existing_integer]
  rfl

/-- Unit-safe Fourier inversion. In the unit block the coordinate
is log(1/1)=0, and rectangle_chart_integer proves the plateau is one.
The original physical inverse normalization is unchanged. -/
theorem rectangle_integer_fourier {kStar t : ℕ} (F : Family kStar)
    (N : ℕ) (k : Fin (kStar+1)) (own : Fin t → Fin k.val)
    (R : Fin k.val → ℝ) (trim : ℝ) (bs : Fin t → Block)
    (y : Fin t → ℕ) (hy : y∈rectangle bs) :
    (integerChartWeight F N k own R trim y:ℂ) =
      ∫ xi : Fin t → ℝ, actualAmplitude F N k own (blockScales bs) R trim xi *
        occurrenceMode (blockScales bs) y xi := by
  let U := blockScales bs
  have hprod :
      (fun xi : Fin t → ℝ => actualAmplitude F N k own U R trim xi *
        occurrenceMode U y xi) =
      fun xi => (frequencyScale ^ t)⁻¹ •
        (physicalFourier t (actualEuclideanChart F N k own U R trim) xi *
          physicalPhase t (WithLp.toLp 2 (logOccurrence U y)) xi) := by
    funext xi
    rw [physicalPhase_occurrenceMode]
    simp only [actualAmplitude,smul_mul_assoc]
  change _ = ∫ xi : Fin t → ℝ, actualAmplitude F N k own U R trim xi *
    occurrenceMode U y xi
  rw [hprod,integral_smul,physical_inverse t _
    (actualEuclideanChart_smooth F N k own U R trim)
    (actualEuclideanChart_compact F N k own U R trim)]
  exact (rectangle_chart_integer F N k own R trim bs y hy).symm

/-- The finite coefficient c is allowed to contain the original signed
physical rho, the complete-integer residue kernel and fixed HB slots.
No positivity or independence across q is inserted as a hypothesis. -/
theorem rectangle_functional_fourier {kStar t : ℕ} (F : Family kStar)
    (N : ℕ) (k : Fin (kStar+1)) (own : Fin t → Fin k.val)
    (R : Fin k.val → ℝ) (trim : ℝ) (bs : Fin t → Block)
    (S : Finset (Fin t → ℕ)) (hS : S⊆rectangle bs)
    (c : (Fin t → ℕ) → ℂ) :
    functional S c (fun y => (integerChartWeight F N k own R trim y:ℂ)) =
      ∫ xi : Fin t → ℝ, actualAmplitude F N k own (blockScales bs) R trim xi *
        functional S c (fun y => occurrenceMode (blockScales bs) y xi) := by
  let U := blockScales bs
  let amp := actualAmplitude F N k own U R trim
  have hint (y : Fin t → ℕ) : Integrable (fun xi : Fin t → ℝ =>
      amp xi * occurrenceMode U y xi) := by
    simpa only [amp,physicalPhase_occurrenceMode] using
      actual_integer_mode_integrable F N k own U R trim y
  calc
    _ = functional S c (fun y => ∫ xi : Fin t → ℝ,amp xi*occurrenceMode U y xi) := by
      unfold functional
      apply Finset.sum_congr rfl
      intro y hy
      rw [rectangle_integer_fourier F N k own R trim bs y (hS hy)]
    _ = ∫ xi : Fin t → ℝ,functional S c (fun y => amp xi*occurrenceMode U y xi) :=
      functional_integral S c _ (fun y _ => hint y)
    _ = _ := by simp_rw [functional_mul]; rfl

/-- Use exactly the same original residueKernel and fixed HB weight
on both sides of full inversion.  No per-frequency pruning is valid. -/
theorem fibre_hb_same_rho_fourier {kStar t : ℕ} (F : Family kStar)
    (N : ℕ) (k : Fin (kStar+1)) (own : Fin t → Fin k.val)
    (R : Fin k.val → ℝ) (trim : ℝ) (bs : Fin t → Block)
    (i : Fin t) (C : Block) (Z : ℝ) (ys : Fin t → ℝ) (rs : Fin t → Role)
    (Q : Finset ℕ) (rho : ℕ → ℂ) :
    exactDiscrepancy (fibre bs i C) Q rho completeProduct N
      (fun y => hbSlots Z ys rs y *
        (integerChartWeight F N k own R trim y:ℂ)) =
      ∫ xi : Fin t → ℝ, actualAmplitude F N k own (blockScales bs) R trim xi *
        exactDiscrepancy (fibre bs i C) Q rho completeProduct N
          (fun y => hbSlots Z ys rs y * occurrenceMode (blockScales bs) y xi) := by
  let S := fibre bs i C
  let c := fun y : Fin t → ℕ => ∑ q∈Q,rho q*residueKernel q N (completeProduct y)
  let h := fun y : Fin t → ℕ => hbSlots Z ys rs y
  have hsub : S⊆rectangle bs := fun y hy => (Finset.mem_filter.mp hy).1
  have hmove (w : (Fin t → ℕ) → ℂ) :
      functional S c (fun y => h y*w y) =
        functional S (fun y => h y*c y) w := by
    unfold functional
    apply Finset.sum_congr rfl
    intro y hy
    ring
  change functional S c (fun y => h y*(integerChartWeight F N k own R trim y:ℂ)) = _
  rw [hmove,rectangle_functional_fourier F N k own R trim bs S hsub]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun xi => by
    change _ = actualAmplitude F N k own (blockScales bs) R trim xi *
      functional S c (fun y => h y*occurrenceMode (blockScales bs) y xi)
    rw [hmove])

/-- A geometrically dead fibre contributes zero to the FULL restored
integral. This does not claim that any separated mode is zero, or that
its retained-cube integral is zero.  The tail is still to be paid. -/
theorem dead_fibre_full_integral_zero {kStar t : ℕ} (F : Family kStar)
    (N : ℕ) (k : Fin (kStar+1)) (own : Fin t → Fin k.val)
    (R : Fin k.val → ℝ) (trim : ℝ) (bs : Fin t → Block)
    (i : Fin t) (C : Block) (Z : ℝ) (ys : Fin t → ℝ) (rs : Fin t → Role)
    (Q : Finset ℕ) (rho : ℕ → ℂ)
    (hz : ∀ y∈fibre bs i C,integerChartWeight F N k own R trim y=0) :
    (∫ xi : Fin t → ℝ, actualAmplitude F N k own (blockScales bs) R trim xi *
        exactDiscrepancy (fibre bs i C) Q rho completeProduct N
          (fun y => hbSlots Z ys rs y * occurrenceMode (blockScales bs) y xi))=0 := by
  rw [←fibre_hb_same_rho_fourier F N k own R trim bs i C Z ys rs Q rho]
  unfold exactDiscrepancy functional
  apply Finset.sum_eq_zero
  intro y hy
  simp [hz y hy]

#print axioms normalized_group_integer
#print axioms normalized_list_integer
#print axioms rectangle_integer_fourier
#print axioms rectangle_functional_fourier
#print axioms fibre_hb_same_rho_fourier
#print axioms dead_fibre_full_integral_zero
end
end ImbalancedChen.P5Z.F043V4RectangleFourier
