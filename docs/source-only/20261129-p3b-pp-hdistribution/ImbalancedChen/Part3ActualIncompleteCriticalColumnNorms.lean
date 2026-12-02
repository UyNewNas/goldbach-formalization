import ImbalancedChen.Part3ActualCriticalScatteringUnitarity
import ImbalancedChen.Part3ActualCompactHeightMellinMoments
import Batteries.Tactic.OpenPrivate

/-! The actual critical boundary column of the original compact height test.
The column is square integrable by the verified scattering unitarity and the
same Mellin transform of the compact test. -/
namespace ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110

noncomputable section
open Set Filter Topology MeasureTheory Matrix Complex UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups FourierTransform SchwartzMap BigOperators Classical
open SmoothZeroHeightSeedProfiles20261026b CompactHeightMellinInversion20261027
open NativeCuspCompactMellinSynthesis20261027 ActualCharacterCuspExpansion20261110
open ActualCriticalCuspEvaluation20261110 ActualCriticalScatteringEntry20261110
open ActualCriticalScatteringReciprocity20261110 ActualCriticalScatteringUnitarity20261110
open ActualParabolicScatteringRows20261110
open private critical_regular from ImbalancedChen.Part3ActualCriticalScatteringRows
open private entry_continuous from ImbalancedChen.Part3ActualCriticalScatteringUnitarity

def frameIndex (N : ℕ) [NeZero N] (h : SL(2,ℤ)) : CuspRowClass N :=
  (nativeCuspEquiv N).symm (nativeFrameOrbit N h)

@[simp] theorem frameIndex_classFrame {N : ℕ} [NeZero N] (b : CuspRowClass N) :
    frameIndex N (classFrame b) = b := (nativeCuspEquiv N).symm_apply_apply b

theorem critical_parameters (t : ℝ) : verticalParameter (1/2) t = criticalPoint t ∧
    1/2 ≤ (criticalPoint t).re ∧ criticalPoint t ≠ 0 ∧ criticalPoint t ≠ 1 := by
  refine ⟨?_, critical_regular t⟩
  unfold verticalParameter criticalPoint
  push_cast
  ring

private theorem eq_source {N : ℕ} [NeZero N] {g g' : SL(2,ℤ)}
    (H : nativeFrameOrbit N g = nativeFrameOrbit N g') (h : SL(2,ℤ)) (s : ℂ) :
    continuedEntry N (NeZero.pos N) g h s = continuedEntry N (NeZero.pos N) g' h s := by
  by_cases e : nativeFrameOrbit N h = nativeFrameOrbit N g'
  · simp only [continuedEntry, horocycleMean, incoming, H, if_pos e]
  · simp only [continuedEntry, horocycleMean, incoming, H, if_neg e]

theorem entry_eq_matrix (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (t : ℝ) :
    continuedEntry N (NeZero.pos N) g h (criticalPoint t) = scatteringMatrix N t (frameIndex N g) (frameIndex N h) := by
  have R (v : SL(2,ℤ)) : nativeFrameOrbit N (classFrame (frameIndex N v)) = nativeFrameOrbit N v :=
    (nativeCuspEquiv N).apply_symm_apply _
  have T := (critical_parameters t).2
  rw [scatteringMatrix,eq_source (R g) (classFrame (frameIndex N h)) _,
    entries_symmetric N _ g (classFrame (frameIndex N h)) _ T.1 T.2.2,eq_source (R h) g _,
    entries_symmetric N _ h g _ T.1 T.2.2]

theorem column_norm_sq (N : ℕ) [NeZero N] (t : ℝ) (b : CuspRowClass N) :
    ∑ a, ‖scatteringMatrix N t a b‖^2 = 1 := by
  let S := scatteringMatrix N t
  have H := congrArg (fun M : Matrix (CuspRowClass N) (CuspRowClass N) ℂ => M b b)
    (actual_critical_scattering_unitary N t).2
  have E : ∑ a, ((‖S a b‖^2 : ℝ) : ℂ) = 1 := by
    simpa only [S,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_mul',
      Complex.ofReal_pow,Matrix.one_apply_eq] using H
  exact_mod_cast E

theorem entry_norm_le (N : ℕ) [NeZero N] (t : ℝ) (a b : CuspRowClass N) :
    ‖scatteringMatrix N t a b‖ ≤ 1 := by
  have H : ‖scatteringMatrix N t a b‖^2 ≤ ∑ k, ‖scatteringMatrix N t k b‖^2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖scatteringMatrix N t i b‖) (Finset.mem_univ a)
  rw [column_norm_sq] at H
  nlinarith [norm_nonneg (scatteringMatrix N t a b)]

def boundaryColumn (N : ℕ) [NeZero N] (h : SL(2,ℤ)) (ψ : SmoothHeightSeed)
    (a : CuspRowClass N) (t : ℝ) : ℂ :=
  (if a = frameIndex N h then star (wave ψ t) else 0) + scatteringMatrix N t a (frameIndex N h)*star (wave ψ (-t))

theorem boundaryColumn_L2 (N : ℕ) [NeZero N] (h : SL(2,ℤ)) (ψ : SmoothHeightSeed)
    (a : CuspRowClass N) : MemLp (boundaryColumn N h ψ a) 2 := by
  let b := frameIndex N h
  have hR : MemLp (fun t : ℝ => star (wave ψ (-t))) 2 :=
    ((wave_L2 ψ).comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))).star
  have hC : Continuous (fun t : ℝ => scatteringMatrix N t a b) :=
    entry_continuous N a b
  have hS : MemLp (fun t : ℝ => scatteringMatrix N t a b*star (wave ψ (-t))) 2 := by
    apply hR.of_le (hC.aestronglyMeasurable.mul hR.1)
    apply ae_of_all
    intro t
    change ‖scatteringMatrix N t a b * star (wave ψ (-t))‖ ≤ ‖star (wave ψ (-t))‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (entry_norm_le N t a b)
  by_cases e : a = frameIndex N h
  · have he : boundaryColumn N h ψ a =
        star (wave ψ) + (fun t => scatteringMatrix N t a b * star (wave ψ (-t))) := by
      funext t
      simp only [boundaryColumn, if_pos e, Pi.add_apply, Pi.star_apply, b]
    rw [he]
    exact (wave_L2 ψ).star.add hS
  · have he : boundaryColumn N h ψ a =
        (fun t => scatteringMatrix N t a b * star (wave ψ (-t))) := by
      funext t
      simp only [boundaryColumn, if_neg e, zero_add, b]
    rw [he]
    exact hS

end
end ImbalancedChen.Part3.ActualIncompleteCriticalColumns20261110
