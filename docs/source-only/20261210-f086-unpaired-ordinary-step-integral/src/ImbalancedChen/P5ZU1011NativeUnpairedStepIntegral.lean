import ImbalancedChen.P5ZU1011NativeRegionalStepIntegral
import ImbalancedChen.P5ZU1011NativeUnpairedPrimeBox
import ImbalancedChen.P5ZU1011NativeDensityLimitTransport

/-! F086 S1: attach the exact unpaired ordinary harmonic mass to its
original fixed region. All original strict/weak gates are retained.
This is only the ordinary density term; fallback and the signed HB
distribution bound are separate obligations. -/
namespace ImbalancedChen.P5Z.U1011NativeUnpairedStepIntegral
noncomputable section
open Set MeasureTheory Filter Topology Classical
open scoped BigOperators
open U11Integral U1011OriginalSixteenArithmeticProducts
open U1011OriginalSixteenJointNearCapCompiler
open U1011OriginalSixteenStaticNativeCompiler (tupleTag)
open P5U1011JointOverlap U1011SameRhoNativePrimeBoxDensity
open U1011NativeDensityLimitTransport U1011NativeUnpairedPrimeBox
open U1011OriginalSixteenEligibilityState U1011OriginalSixteenMixedGatePrimeTests
open U1011SameRhoFixedCellPolyhedralIntegral

def unpairedGates : Fin 6 → MixedGate :=
  let proj (i : Fin 4) : LogFour →L[ℝ] ℝ := ContinuousLinearMap.proj i
  ![⟨-proj 3,-(417/5000 : ℝ),false⟩,
    ⟨proj 3-proj 2,0,true⟩, ⟨proj 2-proj 1,0,true⟩,
    ⟨proj 1-proj 0,0,true⟩, ⟨proj 1,19/125,true⟩,
    ⟨proj 0,59/250,true⟩]

theorem unpairedDomain_eq_mixed : unpairedDomain = mixedRegion unpairedGates := by
  ext v
  simp [unpairedDomain, mixedRegion, unpairedGates, MixedGate.Holds,
    Fin.forall_fin_succ, neg_le_neg_iff]

theorem ordinaryNativeMass_eq_unpaired_step {n N : ℕ} (eta : ℚ) (hN : 1 < N) :
    ordinaryNativeMass n N eta (fun _ => False) =
      nativeUnpaired N (ordinaryStep n eta) := by
  unfold ordinaryNativeMass nativeUnpaired
  change (∑ t ∈ (jointSelector N (fun _ => False)).filter (ordinaryKeep n N),
    ownerLimit n eta (coordinates N t) / (Nat.totient (fullPrefix t) : ℝ)) = _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  rw [ordinaryStep_at_native_tuple eta hN ht, ordinaryKeep]
  by_cases hz : tupleTag n N t = 0 <;> simp [hz]

theorem tendsto_unpaired_ordinaryNativeMass (n : ℕ) (eta : ℚ) :
    Tendsto (fun N : ℕ => ordinaryNativeMass n N eta (fun _ => False)) atTop
      (𝓝 (regionalIntegral unpairedGates n eta)) := by
  apply (tendsto_regional_ordinaryStep unpairedGates n eta).congr'
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
  rw [ordinaryNativeMass_eq_unpaired_step eta hN,
    nativeUnpaired_eq_actualPrimeBox hN, unpairedDomain_eq_mixed]
  rfl

end
end ImbalancedChen.P5Z.U1011NativeUnpairedStepIntegral
