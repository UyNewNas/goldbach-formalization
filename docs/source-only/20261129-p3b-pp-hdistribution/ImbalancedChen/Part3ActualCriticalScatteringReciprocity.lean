import ImbalancedChen.Part3ActualCriticalScatteringEntry
import ImbalancedChen.Part3ActualCriticalScatteringNativeReflection
import ImbalancedChen.Part3ActualScatteringInitialSymmetry

/-! Continued reciprocity for the actual physical scattering entry, with
the same height-one mean and the same native cusp functions. -/
namespace ImbalancedChen.Part3.ActualCriticalScatteringReciprocity20261110

noncomputable section
open Set Filter Topology Complex Matrix Matrix.SpecialLinearGroup UpperHalfPlane MeasureTheory
open scoped MatrixGroups UpperHalfPlane BigOperators ComplexConjugate
open ActualScatteringResidueReciprocity20261110 ActualNativeScatteringConstant20261110
open ActualCriticalScatteringEntry20261110 ActualParabolicScatteringRows20261110
open ActualCharacterCuspExpansion20261110 ActualYoungCriticalCusps20261110
open ActualCriticalCuspEvaluation20261110 ActualCompletedCurveMeans20261110

theorem entries_symmetric (N : ℕ) [NeZero N] (hN : 0 < N) (g h : SL(2,ℤ))
    (s : ℂ) (hs : 1/2 ≤ s.re) (hs1 : s ≠ 1) :
    continuedEntry N hN g h s = continuedEntry N hN h g s := by
  obtain ⟨H,Hd⟩ := continuedEntry_regularity N hN g h
  obtain ⟨J,Jd⟩ := continuedEntry_regularity N hN h g
  apply eq_at_regular_of_initial H J _ (fun e => by norm_num [e] at hs) hs1 (Hd s hs hs1).continuousAt (Jd s hs hs1).continuousAt
  intro w hw
  simp only [continuedEntry_initial N hN _ _ w hw,initial_entry_symmetric N hN g h w]

/-- Schwarz reflection of the physical scattering amplitude, including
the center. Extraction at height one uses the genuine native family. -/
theorem entry_conjugation (N : ℕ) [NeZero N] (hN : 0 < N) (g h : SL(2,ℤ))
    (s : ℂ) (hs : 1/2 ≤ s.re) (hs1 : s ≠ 1) :
    continuedEntry N hN g h (conj s) = conj (continuedEntry N hN g h s) := by
  have hI : incoming N g h (conj s) 1 = conj (incoming N g h s 1) := by
    classical
    by_cases H : nativeFrameOrbit N h = nativeFrameOrbit N g <;> simp [incoming,H]
  have H : horocycleMean N hN g h 1 zero_lt_one (conj s) = conj (horocycleMean N hN g h 1 zero_lt_one s) := by
    simp only [horocycleMean,curveMean,intervalIntegral.integral_of_le zero_le_one,
      ← integral_conj]
    exact integral_congr_ae (Eventually.of_forall (fun x => original_cusp_conjugation N g _ s hs hs1))
  rw [continuedEntry,continuedEntry,map_sub,H,hI]

theorem critical_entry_adjoint (N : ℕ) [NeZero N] (hN : 0 < N) (g h : SL(2,ℤ)) (t : ℝ) :
    continuedEntry N hN g h (criticalPoint (-t)) = conj (continuedEntry N hN h g (criticalPoint t)) := by
  have hs : 1/2 ≤ (criticalPoint t).re := by norm_num [criticalPoint,Complex.mul_re]
  have h1 : criticalPoint t ≠ 1 := by
    intro e
    have H := congrArg Complex.re e
    norm_num [criticalPoint,Complex.mul_re] at H
  have hc : criticalPoint (-t) = conj (criticalPoint t) := by
    apply Complex.ext <;> simp [criticalPoint,Complex.mul_re,Complex.mul_im]
  rw [hc,entry_conjugation N hN g h _ hs h1,entries_symmetric N hN g h _ hs h1]

end
end ImbalancedChen.Part3.ActualCriticalScatteringReciprocity20261110
