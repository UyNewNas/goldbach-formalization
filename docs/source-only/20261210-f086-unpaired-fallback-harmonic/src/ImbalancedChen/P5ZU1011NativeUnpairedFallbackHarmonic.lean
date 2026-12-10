import ImbalancedChen.P5ZU1011NativeRegionalStepIntegral
import ImbalancedChen.P5ZU1011NativeUnpairedPrimeBox

/-! F086 S1: reuse the original fixed fallback cell harmonic limit,
but transport through the actual unpaired selector directly instead
of the absent paired harmonic stack. The original switched Buchstab
kernel, zero-tag cells, and exact weak/strict support are unchanged.
No fallback count upper estimate or numerical endpoint is asserted. -/
namespace ImbalancedChen.P5Z.U1011NativeUnpairedFallbackHarmonic
noncomputable section
open Set MeasureTheory Classical Filter Topology
open scoped BigOperators
open U11Integral U1011OriginalFifteenNativeGridCells
open U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenJointNearCapCompiler
open U1011OriginalSixteenStaticNativeCompiler (tupleTag)
open U1011OriginalSixteenEligibilityState U1011OriginalSixteenMixedGatePrimeTests
open U1011SameRhoFixedCellPolyhedralIntegral U1011NativeUnpairedPrimeBox
open P5U1011JointOverlap

theorem tendsto_unpaired_fallback_harmonic (n : ℕ) (K : ℝ) :
    let cells := Finset.univ.filter (fun j : Grid n =>
      U1011OriginalSixteenStaticCellWinner.chosenTag (gridBox n j) = 0)
    let f := switchedKernel K LiLiuPrereqBuchstab.buchstab
    Tendsto (fun N : ℕ => ∑ t ∈ fallbackTuples n N (fun _ => False),
      f (coordinates N t) / (Nat.totient (fullPrefix t) : ℝ))
      atTop (𝓝 (∑ j ∈ cells,
        ∫ v in cube ∩ (unpairedDomain ∩ cell n j), f v * logWeight v)) := by
  classical
  let cells := Finset.univ.filter (fun j : Grid n => U1011OriginalSixteenStaticCellWinner.chosenTag (gridBox n j) = 0)
  let f := switchedKernel K LiLiuPrereqBuchstab.buchstab
  let step (v : LogFour) := ∑ j ∈ cells, (cell n j).indicator f v
  have hf : ContinuousOn f (Set.univ.pi
      (fun _ : Fin 4 => Icc (417 / 5000 : ℝ) (59 / 250 : ℝ))) :=
    (U11Canonical.continuousOn_canonical_switched_compactBox K).mono
      (fun _ hv => ⟨fun i => (hv i (Set.mem_univ i)).1, fun i => (hv i (Set.mem_univ i)).2⟩)
  have hstep {v : LogFour} (hv : v ∈ cube) :
      step v = if U1011OriginalSixteenStaticCellWinner.chosenTag (gridBox n (owner n v)) = 0 then f v else 0 := by
    have hother {j : Grid n} (hj : j ≠ owner n v) :
        (cell n j).indicator f v = 0 :=
      indicator_of_notMem (fun hm => hj (owner_eq_of_mem n hm).symm) _
    by_cases htag : U1011OriginalSixteenStaticCellWinner.chosenTag (gridBox n (owner n v)) = 0
    · rw [if_pos htag]
      change (∑ j ∈ cells, (cell n j).indicator f v) = f v
      rw [Finset.sum_eq_single (owner n v)]
      · exact indicator_of_mem (owner_mem n hv) _
      · exact fun j _ hj => hother hj
      · exact fun hm => (hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htag⟩)).elim
    · rw [if_neg htag]
      apply Finset.sum_eq_zero
      intro j hj
      exact hother (fun he => htag (he ▸ (Finset.mem_filter.mp hj).2))
  have hsum (N : ℕ) (hN : 1 < N) :
      (∑ t ∈ fallbackTuples n N (fun _ => False),
        f (coordinates N t) / (Nat.totient (fullPrefix t) : ℝ)) =
        nativeUnpaired N step := by
    rw [fallbackTuples, U1011OriginalSixteenJointNativeCompiler.fallbackTuples,
      Finset.sum_filter, nativeUnpaired]
    apply Finset.sum_congr rfl
    intro t ht
    rw [hstep (U1011OriginalFifteenJointNativeRows.joint_coordinates_cube hN ht)]
    change (if tupleTag n N t = 0 then
        f (coordinates N t) / (Nat.totient (fullPrefix t) : ℝ) else 0) =
      (if tupleTag n N t = 0 then f (coordinates N t) else 0) /
        (Nat.totient (fullPrefix t) : ℝ)
    rw [ite_div, zero_div]
  let mass (D : Set LogFour) (N : ℕ) :=
    actualPrimeBoxTestSum N (fun _ : Fin 4 => (417 / 5000 : ℝ)) (fun _ => (59 / 250 : ℝ))
      (D.indicator step)
  let target (D : Set LogFour) := ∑ j ∈ cells,
    ∫ v in cube ∩ (D ∩ cell n j), f v * logWeight v
  have hregion {ι : Type} [Fintype ι] (g : ι → MixedGate) :
      Tendsto (mass (mixedRegion g)) atTop (𝓝 (target (mixedRegion g))) := by
    have hlocal (j : Grid n) :=
      tendsto_actualPrimeBox_mixedRegion (cutGates g n j) f hf
    have ht := tendsto_finsetSum cells (fun j _ => hlocal j)
    simp only [← cut_eq_mixed, ← cube_eq_literal] at ht
    apply ht.congr'
    filter_upwards with N
    unfold mass actualPrimeBoxTestSum
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← Finset.mul_sum]
    congr 1
    unfold step
    by_cases hq : actualPrimeTupleLog N q ∈ mixedRegion g
    · simp only [indicator_of_mem hq]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hc : actualPrimeTupleLog N q ∈ cell n j <;> simp [hq, hc]
    · rw [indicator_of_notMem hq]
      apply Finset.sum_eq_zero
      intro j hj
      exact indicator_of_notMem (fun hm => hq hm.1) _
  let g : Fin 6 → MixedGate :=
    let proj (i : Fin 4) : LogFour →L[ℝ] ℝ := ContinuousLinearMap.proj i
    ![⟨-proj 3,-(417/5000 : ℝ),false⟩,
      ⟨proj 3-proj 2,0,true⟩, ⟨proj 2-proj 1,0,true⟩,
      ⟨proj 1-proj 0,0,true⟩, ⟨proj 1,19/125,true⟩,
      ⟨proj 0,59/250,true⟩]
  have hg : unpairedDomain = mixedRegion g := by
    ext v
    simp [unpairedDomain, mixedRegion, g, MixedGate.Holds,
      Fin.forall_fin_succ, neg_le_neg_iff]
  have ht := hregion g
  rw [← hg] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
  rw [hsum N hN, nativeUnpaired_eq_actualPrimeBox hN]
  rfl

end
end ImbalancedChen.P5Z.U1011NativeUnpairedFallbackHarmonic
