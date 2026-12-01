import ImbalancedChen.P1FiniteAffineDecisionProgram
import ImbalancedChen.P2CanonicalWallPrefixCore

/-!
Elementary affine variation and the canonical ancestor coordinate identity.
The statements are shared with the existing same-piece supplier.
-/
namespace ImbalancedChen.P4AFull87SamePieceCapVariation
noncomputable section
open scoped Classical BigOperators
open P1FiniteAffineDecisionProgram P2CanonicalWallFullResidualPayment

theorem affine_diff {k : ℕ} (a : Affine k) (x y : Fin k → ℝ)
    (t : ℝ) (h : ∀ i, |x i-y i| ≤ t) :
    |a.eval x-a.eval y| ≤ (∑ i, |a.coefficient i|)*t := by
  have he : a.eval x-a.eval y = ∑ i, a.coefficient i*(x i-y i) := by
    simp only [Affine.eval,mul_sub,Finset.sum_sub_distrib]; ring
  rw [he,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem coord_ancestor {r x : ℕ} (hx : r ≤ x.primeFactorsList.length) (N : ℕ) :
    primeHistoryLogCoordinates (N : ℝ) r (rosserAncestor r x.primeFactorsList) =
      actualPrimeTupleLog N (canonicalPrefix r x) := by
  have hrev : (rosserAncestor r x.primeFactorsList).reverse = x.primeFactorsList.reverse.take r := by
    simp only [rosserAncestor,List.reverse_drop]
    congr 1
    omega
  have ha := congrArg List.reverse hrev
  simp only [List.reverse_reverse] at ha
  rw [ha]
  rfl

end
end ImbalancedChen.P4AFull87SamePieceCapVariation
