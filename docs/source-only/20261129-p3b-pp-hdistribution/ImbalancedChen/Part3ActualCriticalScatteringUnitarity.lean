import ImbalancedChen.Part3ActualCriticalScatteringRows
import ImbalancedChen.Part3ActualReflectedCuspSpans
import ImbalancedChen.Part3ActualYoungCuspParameter

/-! The original physical normalized scattering matrix and its pointwise
cusp-family functional equation, including t=0. -/
namespace ImbalancedChen.Part3.ActualCriticalScatteringUnitarity20261110

noncomputable section
open Set Complex Filter Topology Matrix UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups BigOperators
open ActualReflectedCuspSpans20261110 ActualCriticalScatteringEntry20261110
open ActualCriticalCuspEvaluation20261110 ActualCharacterCuspExpansion20261110
open ActualYoungCriticalCusps20261110 ActualCuspDenominatorClasses20261110
open private critical_regular from ImbalancedChen.Part3ActualCriticalScatteringRows

local instance (N : ℕ) : DecidableEq (CuspRowClass N) := Classical.decEq _

private theorem off_center (N : ℕ) [NeZero N] (t : ℝ) (ht : t ≠ 0) (a : CuspRowClass N) :
    (∀ z : ℍ, nativeColumn N t a z =
      ∑ b, scatteringMatrix N t a b*nativeColumn N (-t) b z) ∧
    (∀ c : CuspRowClass N, (scatteringMatrix N t*scatteringMatrix N (-t)) a c =
      (1 : Matrix (CuspRowClass N) (CuspRowClass N) ℂ) a c) := by
  obtain ⟨u,H⟩ := reflected_columns N t ht a
  have J := row_equations N t ht a u H
  have E : u = fun b => scatteringMatrix N t a b := funext (fun b => (J b).2.symm)
  refine ⟨?_,?_⟩
  · intro z
    simpa only [E] using H z
  · intro c
    simpa only [Matrix.mul_apply,E] using (J c).1.symm

private theorem entry_continuous (N : ℕ) [NeZero N] (a b : CuspRowClass N) :
    Continuous (fun t : ℝ => scatteringMatrix N t a b) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have ht := critical_regular t
  exact ((continuedEntry_regularity N (NeZero.pos N) (classFrame a) (classFrame b)).2
    (criticalPoint t) ht.1 ht.2.2).continuousAt.comp (show Continuous criticalPoint by
      unfold criticalPoint
      fun_prop).continuousAt

private theorem column_continuous (N : ℕ) [NeZero N] (a : CuspRowClass N) (z : ℍ) :
    Continuous (fun t : ℝ => nativeColumn N t a z) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have ht := critical_regular t
  exact (parameterFamily_differentiable ((youngCuspEquiv N).symm (nativeCuspEquiv N a))
    z (criticalPoint t) ht.1 ht.2.2).continuousAt.comp (show Continuous criticalPoint by
      unfold criticalPoint
      fun_prop).continuousAt

/-- The original orbit-indexed Eisenstein functions satisfy their
physical functional equation pointwise in space at every critical
height. Continuity passes through the coalescing powers at the center. -/
theorem actual_critical_functional_equation (N : ℕ) [NeZero N] (t : ℝ) (a : CuspRowClass N)
    (z : ℍ) : nativeColumn N t a z =
      ∑ b, scatteringMatrix N t a b*nativeColumn N (-t) b z := by
  have E := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (column_continuous N a z)
    (continuous_finsetSum _ (fun b _ => (entry_continuous N a b).mul
      ((column_continuous N b z).comp continuous_neg))) (fun v hv => (off_center N v hv a).1 z)
  exact congrFun E t

/-- Exact matrix product of the physical native scattering and its
reflected parameter. This includes t=0 without dividing by 2it. -/
theorem reflected_product (N : ℕ) [NeZero N] (t : ℝ) :
    scatteringMatrix N t*scatteringMatrix N (-t) = 1 := by
  ext a c
  have hc : Continuous (fun v : ℝ => (scatteringMatrix N v*scatteringMatrix N (-v)) a c) := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ (fun b _ => (entry_continuous N a b).mul
      ((entry_continuous N b c).comp continuous_neg))
  have E := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hc
    (continuous_const (y := (1 : Matrix (CuspRowClass N) (CuspRowClass N) ℂ) a c))
    (fun v hv => (off_center N v hv a).2 c)
  exact congrFun E t

/-- Both unitary identities for the actual finite scattering matrix in
the unit-leading, width-normalized native cusp basis at original level. -/
theorem actual_critical_scattering_unitary (N : ℕ) [NeZero N] (t : ℝ) :
    scatteringMatrix N t*(scatteringMatrix N t).conjTranspose = 1 ∧
    (scatteringMatrix N t).conjTranspose*scatteringMatrix N t = 1 := by
  constructor
  · rw [← reflected_adjoint,reflected_product]
  · rw [← reflected_adjoint]
    simpa only [neg_neg] using reflected_product N (-t)

end
end ImbalancedChen.Part3.ActualCriticalScatteringUnitarity20261110
