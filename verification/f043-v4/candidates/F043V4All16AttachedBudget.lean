import ImbalancedChen.F043V4All16ComputedSource
import ImbalancedChen.P5All16ComputedMarkedTensorBudget

/-!
F043.6.roles / F043.word.rev1. SOURCE CANDIDATE, not kernel accepted.
Connect the V4 explicit-e atom to the historical beta-attached tensor
on the very same certified key and original selected/W program.
The two expressions are identified through their common literal raw atom,
not through a pointwise identification of unrelated coefficient sequences.
The historical gamma bounds and restoring scalar budget apply to the
attached representation only. No wall or capacity estimate is asserted.
-/
namespace ImbalancedChen.P5Z.F043V4WholeCell
noncomputable section
open Classical Set
open scoped BigOperators
open ImbalancedChen ImbalancedChen.F043V4
open All16MarkedCommonFineSource All16MarkedFineScalarBudget
open All16MarkedCommonFineAssembly
open PresievedRoughGateMeshReserve All16FineMeshGateScalar

theorem computedTensorAtom_eq_attached {n N m r : ℕ}
    (hN : 1 < N) {eta : ℚ} (heta : 0 < eta)
    (rho B : ℝ) (M : Set (ℝ × ℝ))
    {k : Key n m r} (hk : k ∈ certifiedKeys n m r eta rho M)
    (A : ℝ) (F : ℕ → ℝ) :
    computedTensorAtom n N m r eta rho B A k F =
      All16ComputedMarkedTensorBudget.scalar n N m r eta 1 A k *
      All16ComputedMarkedTensorBudget.tensor n N m r eta rho B A k F := by
  calc
    _ = rawAtomLinear n N m r eta rho B k F :=
      (certified_rawAtom_eq_computedTensorAtom (A := A) (le_of_lt hN) hk F).symm
    _ = _ := All16ComputedMarkedTensorBudget.raw_atom_eq_computed_tensor
      hN heta rho B M hk A F

/-- State signs are put into the original restoring scalar, not into
the third gamma or the physical mask. The very same attached tensor
can then consume the historical absolute scalar budget. -/
theorem signedComputedTensorAtom_eq_attached {n N m r : ℕ}
    (hN : 1 < N) {eta : ℚ} (heta : 0 < eta)
    (rho B epsilon : ℝ) (M : Set (ℝ × ℝ))
    {k : Key n m r} (hk : k ∈ certifiedKeys n m r eta rho M)
    (A : ℝ) (F : ℕ → ℝ) :
    epsilon * computedTensorAtom n N m r eta rho B A k F =
      All16ComputedMarkedTensorBudget.scalar n N m r eta epsilon A k *
      All16ComputedMarkedTensorBudget.tensor n N m r eta rho B A k F := by
  rw [computedTensorAtom_eq_attached hN heta rho B M hk A F,
    All16ComputedMarkedTensorBudget.scalar_eq_mul n N m r eta epsilon A k]
  ring

#print axioms computedTensorAtom_eq_attached
#print axioms signedComputedTensorAtom_eq_attached
end
end ImbalancedChen.P5Z.F043V4WholeCell
