import ImbalancedChen.P5OriginalJointPresievedLongAP
import ImbalancedChen.P5All16ComputedMarkedTensorBudget
import ImbalancedChen.P5OriginalPresievedRoughRank

/-!
F086 V4: actual adopted-mask long AP on the historical ALL16 computed tensor.
SOURCE ONLY. Historical imports must be restored and replayed before acceptance.
The cutoff is on the complete physical modulus, not on any individual group.
The independently defined arithmetic remainder is retained with its exact
coefficient. No arbitrary arithmetic mask is claimed to be Cartesian.
-/
namespace ImbalancedChen.P5Z.OriginalJointPresievedLongTensor

noncomputable section
open Classical Set
open scoped BigOperators
open OriginalJointPresievedCompiler OriginalJointPresievedLongAP
open OriginalCommonBetaActualParameters OriginalJointCommonBetaModel
open OriginalJointPresievedArithmeticSupport
open All16ActualInnerWallReconstruction All16MarkedFineScalarBudget
open All16MarkedCommonFineAssembly All16ComputedMarkedTensorBudget

def longTest (N Q q : ℕ) : ℝ :=
  if Q < q then part3PrimeAPError N N q else 0

/-- Exact test on the full displayed support; zeros disappear only by
their actual coefficient. No cutoff is inserted in the individual groups. -/
theorem longAP_eq_full_test (n N Q : ℕ) (eta : ℚ) (w B : ℝ)
    (E : ℕ × ℕ → Prop) :
    longAP n N Q eta w B E =
      ∑ q ∈ jointSupport n N eta w E,
        jointPresievedSigma n N eta w B E q * longTest N Q q := by
  unfold longAP longSupport OriginalJointPresievedCentrePayment.activeSupport
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases hz : jointPresievedSigma n N eta w B E q = 0 <;>
    by_cases hc : Q < q <;> simp [longTest, hz, hc]

/-- The historical geometric supplier is used only with its actual mask
pullback. In particular no all-E WholeCell coverage assertion is made. -/
theorem longAP_eq_computed_tensor_add_remainder
    (R n N m Q : ℕ) (hN : 1 < N) (eta : ℚ) (heta : 0 < eta)
    (rho B : ℝ) (M : Set (ℝ × ℝ)) (A : ∀ r, Key n m r → ℝ) :
    longAP n N Q eta ((N : ℝ) ^ rho) B
      (U1011OriginalPairedRowPrimeTests.nativeMask M N) =
      (∑ r ∈ Finset.range (R + 1), ∑ k ∈ certifiedKeys n m r eta rho M,
        scalar n N m r eta 1 (A r k) k *
          tensor n N m r eta rho B (A r k) k (longTest N Q)) +
      ∑ q ∈ remainderSupport R n N m eta rho M,
        remainderRho R n N m eta rho B M q * longTest N Q q := by
  rw [longAP_eq_full_test]
  exact actual_all16_computed_tensor_plus_remainder R n N m hN eta heta rho B M A
    (longTest N Q)

/-- Specialize to the literal adopted E0/E1 deletion mask, once only. -/
theorem adopted_longAP_eq_computed_tensor_add_remainder
    (R n N m Q : ℕ) (hN : 1 < N) (eta : ℚ) (heta : 0 < eta)
    (rho B : ℝ) (A : ∀ r, Key n m r → ℝ) :
    longAP n N Q eta ((N : ℝ) ^ rho) B
      (FullMask.P1E0E1.deletionMask (N : ℝ)) =
      (∑ r ∈ Finset.range (R + 1),
        ∑ k ∈ certifiedKeys n m r eta rho FullMask.P1E0E1.pairRegion,
          scalar n N m r eta 1 (A r k) k *
            tensor n N m r eta rho B (A r k) k (longTest N Q)) +
      ∑ q ∈ remainderSupport R n N m eta rho FullMask.P1E0E1.pairRegion,
        remainderRho R n N m eta rho B FullMask.P1E0E1.pairRegion q *
          longTest N Q q := by
  simpa only [U1011OriginalPairedRowPrimeTests.nativeMask_actual_adopted] using
    longAP_eq_computed_tensor_add_remainder R n N m Q hN eta heta rho B
      FullMask.P1E0E1.pairRegion A

/-- Unlike a generic residual of two unrelated weights, this remainder
is a restriction of ONE physical coefficient, by original pair uniqueness. -/
theorem remainderRho_eq_joint_on_support
    {R n N m q : ℕ} {eta : ℚ} {rho B : ℝ} {M : Set (ℝ × ℝ)}
    (hN : 1 < N) (heta : 0 < eta)
    (hw : ∀ t ∈ U1011OriginalSixteenJointNearCapCompiler.ordinaryTuples n N
      (U1011OriginalPairedRowPrimeTests.nativeMask M N),
      (N : ℝ) ^ rho ≤ U1011OriginalSixteenJointNearCapCompiler.Z n N eta t)
    (hq : q ∈ remainderSupport R n N m eta rho M) :
    remainderRho R n N m eta rho B M q =
      jointPresievedSigma n N eta ((N : ℝ) ^ rho) B
        (U1011OriginalPairedRowPrimeTests.nativeMask M N) q := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
  have ha0 := (Finset.mem_filter.mp ha).1
  have hf : (remainderPairs R n N m eta rho M).filter
      (fun z => pairModulus z = pairModulus a) = {a} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz, heq⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_singleton.mpr
        (pair_modulus_injective hN heta _ hw (Finset.mem_filter.mp hz).1 ha0 heq)
    · intro hz
      have heq := Finset.mem_singleton.mp hz
      subst z
      exact Finset.mem_filter.mpr ⟨ha, rfl⟩
  rw [remainderRho, hf, Finset.sum_singleton]
  exact (jointSigma_eq_row (B := B) hN heta hw (pair_to_joint_mem ha0)).symm

theorem remainderRho_zero_off_support
    (R n N m : ℕ) (eta : ℚ) (rho B : ℝ) (M : Set (ℝ × ℝ)) {q : ℕ}
    (hq : q ∉ remainderSupport R n N m eta rho M) :
    remainderRho R n N m eta rho B M q = 0 := by
  unfold remainderRho
  apply Finset.sum_eq_zero
  intro z hz
  obtain ⟨hz, heq⟩ := Finset.mem_filter.mp hz
  exact (hq (Finset.mem_image.mpr ⟨z, hz, heq⟩)).elim

/-- Actual remainder has unit amplitude and original active physical cap.
No claim is made about the size of its AP discrepancy. -/
theorem active_remainder_profile {R n N m q : ℕ} {eta : ℚ}
    {nu epsilon : ℝ} {M : Set (ℝ × ℝ)}
    (hN : 1 < N) (heta : 0 < eta) (hnu : 0 < nu) (he : 0 < epsilon)
    (heBudget : epsilon < epsilonBudget n eta nu)
    (hnz : remainderRho R n N m eta (nu * epsilon ^ 2)
      ((N : ℝ) ^ (nu * epsilon)) M q ≠ 0) :
    0 < q ∧ Squarefree q ∧ q.Coprime N ∧
      |remainderRho R n N m eta (nu * epsilon ^ 2)
        ((N : ℝ) ^ (nu * epsilon)) M q| ≤ 1 ∧
      (q : ℝ) < (N : ℝ) ^ (153 / 256 : ℝ) := by
  have hmem : q ∈ remainderSupport R n N m eta (nu * epsilon ^ 2) M := by
    by_contra h
    exact hnz (remainderRho_zero_off_support R n N m eta _
      ((N : ℝ) ^ (nu * epsilon)) M h)
  have heq := remainderRho_eq_joint_on_support (B := (N : ℝ) ^ (nu * epsilon))
    hN heta (fun t ht => (parameters_on_joint_row hN heta hnu he heBudget ht).1) hmem
  rw [heq] at hnz ⊢
  exact actual_joint_arithmetic_support hN heta hnu he heBudget _ hnz

#print axioms longAP_eq_full_test
#print axioms adopted_longAP_eq_computed_tensor_add_remainder
#print axioms remainderRho_eq_joint_on_support
#print axioms active_remainder_profile

end
end ImbalancedChen.P5Z.OriginalJointPresievedLongTensor
