import ImbalancedChen.P5ZU1011V4TagZeroCellAssembly
import ImbalancedChen.P5ZU1011V4FallbackGeometry
import ImbalancedChen.P5ZU1011V4RoughTotientMean
import ImbalancedChen.P5ZU1011OriginalJointHarmonic

/-! F086 V4: connect the exact native Tag0 source to the fixed-cell
masked test sum. SOURCE_ONLY; no PP distribution assertion. -/
namespace ImbalancedChen.P5Z.U1011V4NativeFallbackMean
noncomputable section
open Set MeasureTheory Filter Topology Classical
open scoped BigOperators
open U11Integral U11Canonical
open U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenNativeHarmonic
open U1011OriginalSixteenJointNativeCompiler (fallbackTuples)
open U1011OriginalSixteenStaticNativeCompiler (tupleTag ownerBox)
open U1011OriginalFifteenJointNativeRows (joint_coordinates_cube)
open U1011OriginalJointHarmonic (nativeJoint nativeJoint_eq_native10_add_native11)
open U1011OriginalPairedFixedMaskHarmonic (outerUnion keptDomain originalDomain_outerUnion)
open U1011OriginalPairedRowPrimeTests (nativeMask Row)
open U1011V4FixedCellPrimeTests
open P5U1011JointOverlap

theorem nativeJoint_cell_test {N : ℕ} (hN : 1<N)
    (n : ℕ) (j : Grid n) (S : Finset Row) (f : LogFour → ℝ) :
    nativeJoint N (nativeMask (outerUnion S) N) ((cell n j).indicator f) =
      boxTest (lowCell n j) f N + boxTest (retainedCell n j S) f N := by
  rw [nativeJoint_eq_native10_add_native11 hN,
    U1011OriginalSixteenU10Geometry.native10_eq_actualPrimeBox hN,
    U1011OriginalPairedRowPrimeTests.nativeHarmonicSum_eq_fixedMask_box hN,
    originalDomain_outerUnion]
  have hlow : U1011OriginalSixteenU10Geometry.domain10.indicator ((cell n j).indicator f) =
      (lowCell n j).indicator f := by
    funext v
    by_cases hd : v ∈ U1011OriginalSixteenU10Geometry.domain10 <;>
      by_cases hc : v ∈ cell n j <;> simp [lowCell,hd,hc,Set.indicator_apply]
  have hhigh : (keptDomain S).indicator ((cell n j).indicator f) =
      (retainedCell n j S).indicator f := by
    funext v
    by_cases hd : v ∈ keptDomain S <;>
      by_cases hc : v ∈ cell n j <;> simp [retainedCell,hd,hc,Set.indicator_apply]
  simpa only [boxTest, hlow, hhigh]

theorem sum_tagZero_cell_indicator {n : ℕ} {v : LogFour}
    (hv : v ∈ cube) (f : LogFour → ℝ) :
    (∑ j ∈ tagZeroCells n, (cell n j).indicator f v) =
      if U1011OriginalSixteenStaticCellWinner.chosenTag (gridBox n (owner n v)) = 0
      then f v else 0 := by
  classical
  by_cases hz : U1011OriginalSixteenStaticCellWinner.chosenTag (gridBox n (owner n v)) = 0
  · have hmem : owner n v ∈ tagZeroCells n := by simp [tagZeroCells,hz]
    rw [if_pos hz, Finset.sum_eq_single_of_mem (owner n v) hmem]
    · exact indicator_of_mem (owner_mem n hv) _
    · intro j _ hne
      exact indicator_of_notMem (fun hj => hne (owner_eq_of_mem n hj).symm) _
  · rw [if_neg hz]
    apply Finset.sum_eq_zero
    intro j hj
    exact indicator_of_notMem (fun hc => hz (by
      rw [owner_eq_of_mem n hc]
      exact (Finset.mem_filter.mp hj).2)) _

theorem native_fallback_eq_tagZeroBoxMean {N : ℕ} (hN : 1<N)
    (n : ℕ) (S : Finset Row) (f : LogFour → ℝ) :
    (∑ t ∈ fallbackTuples n N (nativeMask (outerUnion S) N),
      f (coordinates N t) / (Nat.totient (fullPrefix t) : ℝ)) =
      tagZeroBoxMean n S f N := by
  unfold tagZeroBoxMean
  simp_rw [← nativeJoint_cell_test hN n _ S f]
  unfold nativeJoint
  rw [Finset.sum_comm]
  unfold fallbackTuples
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.sum_div, sum_tagZero_cell_indicator (joint_coordinates_cube hN ht)]
  by_cases hz : tupleTag n N t = 0
  · have hz' : U1011OriginalSixteenStaticCellWinner.chosenTag
        (gridBox n (owner n (coordinates N t))) = 0 := hz
    simp [hz,hz']
  · have hz' : U1011OriginalSixteenStaticCellWinner.chosenTag
        (gridBox n (owner n (coordinates N t))) ≠ 0 := hz
    simp [hz,hz']

theorem roughTotientMean_eq_tagZeroBoxMean {N : ℕ} (hN : 1<N)
    (n : ℕ) (S : Finset Row) :
    roughTotientMean N (fallbackTuples n N (nativeMask (outerUnion S) N)) =
      tagZeroBoxMean n S roughLogKernel N := by
  rw [← native_fallback_eq_tagZeroBoxMean hN n S roughLogKernel]
  simp only [roughTotientMean,fullPrefix_eq_multiplier,coordinates,slots,jointBoxSlots]

theorem continuousOn_roughLogKernel :
    ContinuousOn roughLogKernel (univ.pi (fun _ : Fin 4 =>
      Icc (417/5000 : ℝ) (59/250 : ℝ))) := by
  have hc : ContinuousOn (switchedKernel 1 LiLiuPrereqBuchstab.buchstab) compactBox :=
    continuousOn_canonical_switched_compactBox 1
  have hsub : univ.pi (fun _ : Fin 4 => Icc (417/5000 : ℝ) (59/250 : ℝ)) ⊆ compactBox := by
    intro v hv
    exact ⟨fun i => (hv i (mem_univ i)).1,fun i => (hv i (mem_univ i)).2⟩
  simpa [roughLogKernel,switchedKernel] using hc.mono hsub

theorem tendsto_native_fallback_roughTotientMean (n : ℕ) (S : Finset Row) :
    Tendsto (fun N => roughTotientMean N
      (fallbackTuples n N (nativeMask (outerUnion S) N))) atTop
      (𝓝 (tagZeroBoxIntegral n S roughLogKernel)) := by
  have h := tendsto_tagZeroBoxMean n S roughLogKernel continuousOn_roughLogKernel
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N hN
  exact (roughTotientMean_eq_tagZeroBoxMean hN n S).symm

end
end ImbalancedChen.P5Z.U1011V4NativeFallbackMean
