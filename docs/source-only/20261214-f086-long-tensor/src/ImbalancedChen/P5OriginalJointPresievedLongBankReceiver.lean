import ImbalancedChen.P5OriginalJointPresievedWallLogPayment
import ImbalancedChen.P5OriginalJointPresievedMovingMeshBudget

/-! F086 V4: actual ALL16 long bank receiver.
SOURCE ONLY / UNCOMPILED. The uniform atom estimate is an OPEN internal
F043 obligation, not an external input and not a root proof. -/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
noncomputable section
open Classical Filter Set
open scoped BigOperators
open OriginalJointPresievedLongAP OriginalCommonBetaActualParameters
open OriginalPresievedRoughRank
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16MarkedCommonFineAssembly All16ComputedMarkedTensorBudget

/-- Pay the actual signed bank, not an independent family of weights.
The true per-key A is retained. D must bound the complete tensor
including the beta-attached third group and the physical cutoff. -/
theorem actual_long_bank_abs_le
    (R n N m Q : ℕ) (eta : ℚ) (rho B : ℝ)
    (M : Set (ℝ × ℝ)) (A : ∀ r, Key n m r → ℝ)
    {D : ℝ} (hD : 0 ≤ D)
    (hatom : ∀ r ∈ Finset.range (R+1),
      ∀ k ∈ certifiedKeys n m r eta rho M,
        |tensor n N m r eta rho B (A r k) k (longTest N Q)| ≤ D) :
    |∑ r ∈ Finset.range (R+1), ∑ k ∈ certifiedKeys n m r eta rho M,
      scalar n N m r eta 1 (A r k) k *
        tensor n N m r eta rho B (A r k) k (longTest N Q)| ≤
      scalarBudget R n m * D := by
  calc
    _ ≤ ∑ r ∈ Finset.range (R+1),
        |∑ k ∈ certifiedKeys n m r eta rho M,
          scalar n N m r eta 1 (A r k) k *
            tensor n N m r eta rho B (A r k) k (longTest N Q)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range (R+1),
        ∑ k ∈ certifiedKeys n m r eta rho M,
          |scalar n N m r eta 1 (A r k) k| * D := by
      apply Finset.sum_le_sum
      intro r hr
      calc
        _ ≤ ∑ k ∈ certifiedKeys n m r eta rho M,
            |scalar n N m r eta 1 (A r k) k *
              tensor n N m r eta rho B (A r k) k (longTest N Q)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro k hk
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hatom r hr k hk) (abs_nonneg _)
    _ = (∑ r ∈ Finset.range (R+1), ∑ k ∈ certifiedKeys n m r eta rho M,
          |scalar n N m r eta 1 (A r k) k|) * D := by
      simp only [Finset.sum_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hD
      simpa using computed_scalar_mass_le R n N m eta rho 1 M A

/-- Exact adopted-mask receiver; no new PP theorem is supplied here.
The two bounds are kept separate, on precisely the two source pieces. -/
theorem adopted_longAP_abs_le_bank_add_wall
    (R n N m Q : ℕ) (hN : 1 < N) (eta : ℚ) (heta : 0 < eta)
    (rho B : ℝ) (A : ∀ r, Key n m r → ℝ)
    {D W : ℝ} (hD : 0 ≤ D)
    (hatom : ∀ r ∈ Finset.range (R+1),
      ∀ k ∈ certifiedKeys n m r eta rho FullMask.P1E0E1.pairRegion,
        |tensor n N m r eta rho B (A r k) k (longTest N Q)| ≤ D)
    (hwall : |∑ q ∈ remainderSupport R n N m eta rho FullMask.P1E0E1.pairRegion,
      remainderRho R n N m eta rho B FullMask.P1E0E1.pairRegion q *
        longTest N Q q| ≤ W) :
    |longAP n N Q eta ((N:ℝ)^rho) B
      (FullMask.P1E0E1.deletionMask (N:ℝ))| ≤
      scalarBudget R n m * D + W := by
  rw [adopted_longAP_eq_computed_tensor_add_remainder R n N m Q hN eta heta rho B A]
  exact (abs_add_le _ _).trans
    (add_le_add (actual_long_bank_abs_le R n N m Q eta rho B
      FullMask.P1E0E1.pairRegion A hD hatom) hwall)

/-- Moving-mesh sufficient quantitative contract, for any fixed rank.
C is one constant for all cells. This inequality does not prove the
required F043 licence, nor uniformity of chart/smoothing constants. -/
theorem adopted_logFourMesh_longAP_abs_le
    (R n N Q : ℕ) (hN : 1 < N) (hL : 1 ≤ Real.log (N:ℝ))
    (eta : ℚ) (heta : 0 < eta) (rho B : ℝ)
    (A : ∀ r, Key n (logFourMesh N) r → ℝ)
    {C W : ℝ} (hC : 0 ≤ C)
    (hatom : ∀ r ∈ Finset.range (R+1),
      ∀ k ∈ certifiedKeys n (logFourMesh N) r eta rho FullMask.P1E0E1.pairRegion,
        |tensor n N (logFourMesh N) r eta rho B (A r k) k (longTest N Q)| ≤
          C*(N:ℝ)/(Real.log (N:ℝ))^(4*(4+R)+4))
    (hwall : |∑ q ∈ remainderSupport R n N (logFourMesh N) eta rho FullMask.P1E0E1.pairRegion,
      remainderRho R n N (logFourMesh N) eta rho B FullMask.P1E0E1.pairRegion q *
        longTest N Q q| ≤ W) :
    |longAP n N Q eta ((N:ℝ)^rho) B
      (FullMask.P1E0E1.deletionMask (N:ℝ))| ≤
      (((R+1:ℝ)*(n+1:ℝ)^4*3^(4+R))*C) *
        (N:ℝ)/(Real.log (N:ℝ))^(4:ℕ) + W := by
  exact (adopted_longAP_abs_le_bank_add_wall R n N (logFourMesh N) Q hN eta heta rho B A
    (by positivity) hatom hwall).trans
      (add_le_add_right (logFourMesh_bank_payment hC hL) W)

#print axioms actual_long_bank_abs_le
#print axioms adopted_longAP_abs_le_bank_add_wall
#print axioms adopted_logFourMesh_longAP_abs_le
end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
