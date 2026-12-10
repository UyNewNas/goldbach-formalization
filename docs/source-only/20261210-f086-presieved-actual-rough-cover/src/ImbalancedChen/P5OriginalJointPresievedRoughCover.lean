import ImbalancedChen.P5OriginalJointCommonBetaModel
import ImbalancedChen.P5PresievedRoughSmoothCover

/-! F086 S1: apply the historical rough smooth cover to an actual retained
all16 presieved row. The strict lower/upper cutoff separation follows from
the existing beta budget, including W16. Preserve the exact rough vector,
its original strict gates, and both kinds of boundary reserve. This is
pointwise control, not a paid boundary count or a signed distribution bound. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedRoughCover
noncomputable section
open Classical
open U1011OriginalSixteenArithmeticProducts P5U1011JointOverlap
open U1011OriginalSixteenCommonSmallParameters (owner_mem_selected)
open OriginalOrdinaryCommonBetaModel OriginalCommonBetaActualParameters
open OriginalPresievedRoughPrimeSlots JointPresievedSlotAffineRealization
open PresievedRoughSmoothCover
open U1011OriginalSixteenJointNearCapCompiler (ordinaryTuples Z D)
open U1011OriginalSixteenStaticNativeCompiler (selectedPolicy ownerBox tupleTag)
open U1011OriginalSixteenNearCapBoxProfiles (cutoffExponent physicalResidual)

theorem actual_joint_row_rough_cover {n N d : ℕ} {eta : ℚ}
    (hN : 1 < N) (heta : 0 < eta) {nu epsilon : ℝ}
    (hnu : 0 < nu) (he : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    {E : ℕ × ℕ → Prop} {t : Four} (ht : t ∈ ordinaryTuples n N E)
    (hd : d ∈ fixedRoughSupport (ordinaryRetainOdd (D n N eta t)) N
      (Nat.ceil (Z n N eta t)) ((N : ℝ) ^ (nu * epsilon ^ 2)) (Z n N eta t))
    (fine : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let rho := nu * epsilon ^ 2
    let zeta := (cutoffExponent (selectedPolicy n N t) (ownerBox n N t) eta : ℝ)
    let ell := (physicalResidual (selectedPolicy n N t) (ownerBox n N t) eta : ℝ)
    let ps := rowSlots n N eta ((N : ℝ) ^ rho) t d
    let v := actualPrimeTupleLog N (slotVector ps)
    rho < zeta ∧
    roughCover true ps.length rho zeta ell fine δ v ≤ 1 ∧
    1 ≤ roughCover false ps.length rho zeta ell fine δ v ∧
    ∀ inner : Bool, roughCover inner ps.length rho zeta ell fine δ v - 1 ≠ 0 →
      reserve inner ps.length rho zeta ell fine δ v := by
  let rho := nu * epsilon ^ 2
  let zeta := (cutoffExponent (selectedPolicy n N t) (ownerBox n N t) eta : ℝ)
  let ell := (physicalResidual (selectedPolicy n N t) (ownerBox n N t) eta : ℝ)
  have htag : tupleTag n N t ≠ 0 := (Finset.mem_filter.mp ht).2
  have hj := owner_mem_selected htag
  have hcut : (cutoffMin n eta : ℝ) ≤ zeta := by
    exact_mod_cast cutoffMin_le_cell eta _ hj
  have he8 : epsilon ≤ 1/8 := heBudget.le.trans (min_le_left _ _)
  have heCut : epsilon ≤ (cutoffMin n eta : ℝ) / nu :=
    heBudget.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heSq : epsilon ^ 2 < epsilon := by
    nlinarith [mul_pos he (show 0 < 1 - epsilon by linarith)]
  have hstrict : rho < zeta := (mul_lt_mul_of_pos_left heSq hnu).trans_le
    ((by simpa only [mul_comm] using (le_div_iff₀ hnu).mp heCut :
      nu * epsilon ≤ (cutoffMin n eta : ℝ)).trans hcut)
  have hL : 1 < (N : ℝ) ^ ell :=
    (U1011OriginalSixteenJointNearCapCompiler.compiled_legality hN heta ht).2.1
  change d ∈ fixedRoughSupport (ordinaryRetainOdd ((N : ℝ) ^ ell)) N
    (Nat.ceil (Z n N eta t)) ((N : ℝ) ^ rho) ((N : ℝ) ^ zeta) at hd
  have hp := retained_rough_point hN rho zeta ell hL hd
  have hcover := actual_rough_smooth_sandwich hN rho zeta ell hstrict hL hd fine hδ
  refine ⟨hstrict, hcover.1, hcover.2, ?_⟩
  intro inner herr
  apply smooth_error_supported hstrict ell fine inner hδ hp.1
  simpa only [roughIndicator, if_pos hp.2] using herr

end
end ImbalancedChen.P5Z.OriginalJointPresievedRoughCover
