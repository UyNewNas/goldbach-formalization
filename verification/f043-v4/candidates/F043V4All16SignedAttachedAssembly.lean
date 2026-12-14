import ImbalancedChen.F043V4All16AttachedBudget

/-!
F043.6.roles / F043.word.rev1. SOURCE CANDIDATE, not kernel accepted.
The same by-key explicit-e source, signed restoring scalar and historical
L1 budget are bound in one statement. No assertion of wall smallness,
capacity licensing, HB window estimates or PP saving.
-/
namespace ImbalancedChen.P5Z.F043V4WholeCell
noncomputable section
open Classical Set
open scoped BigOperators
open ImbalancedChen ImbalancedChen.F043V4
open U1011OriginalSixteenArithmeticProducts
open OriginalOrdinaryPresievedSigma OriginalJointPresievedCompiler
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16MarkedCommonFineAssembly
open PresievedRoughGateMeshReserve All16FineMeshGateScalar
open ActualInnerMeshSeparatedGamma OriginalOrdinaryCommonBetaModel

/-- The original signed source with its unchanged arithmetic remainder,
and the restoring L1 budget for precisely the same key-dependent tensors. -/
theorem actual_all16_signed_attached_with_budget (R n N m : ℕ)
    (hN : 1 < N) (eta : ℚ) (heta : 0 < eta)
    (rho B epsilon : ℝ) (M : Set (ℝ × ℝ)) (A : ∀ r, Key n m r → ℝ)
    (F : ℕ → ℝ) :
    (epsilon * (∑ q ∈ jointSupport n N eta ((N : ℝ) ^ rho)
      (U1011OriginalPairedRowPrimeTests.nativeMask M N),
      jointPresievedSigma n N eta ((N : ℝ) ^ rho) B
        (U1011OriginalPairedRowPrimeTests.nativeMask M N) q * F q) =
      (∑ r ∈ Finset.range (R + 1), ∑ k ∈ certifiedKeys n m r eta rho M,
        All16ComputedMarkedTensorBudget.scalar n N m r eta epsilon (A r k) k *
          All16ComputedMarkedTensorBudget.tensor n N m r eta rho B (A r k) k F) +
      epsilon * ∑ q ∈ remainderSupport R n N m eta rho M,
        remainderRho R n N m eta rho B M q * F q) ∧
    ((∑ r ∈ Finset.range (R + 1), ∑ k ∈ certifiedKeys n m r eta rho M,
      |All16ComputedMarkedTensorBudget.scalar n N m r eta epsilon (A r k) k|) ≤
        |epsilon| * scalarBudget R n m) := by
  constructor
  · rw [actual_all16_signed_computed_source_byKey R n N m hN eta heta
      rho B epsilon M A F]
    apply congrArg (fun x : ℝ => x +
      epsilon * ∑ q ∈ remainderSupport R n N m eta rho M,
        remainderRho R n N m eta rho B M q * F q)
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro k hk
    exact signedComputedTensorAtom_eq_attached hN heta rho B epsilon M hk (A r k) F
  · exact All16ComputedMarkedTensorBudget.computed_scalar_mass_le R n N m eta rho epsilon M A

#print axioms actual_all16_signed_attached_with_budget
end
end ImbalancedChen.P5Z.F043V4WholeCell
