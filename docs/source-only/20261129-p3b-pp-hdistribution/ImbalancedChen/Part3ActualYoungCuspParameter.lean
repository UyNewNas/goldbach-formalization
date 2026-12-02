import ImbalancedChen.Part3ActualYoungCuspFamilyInitial
import ImbalancedChen.Part3ActualYoungOrdinaryParameter

/-! Parameter differentiability of the actual Young Cramer families at all
native cusps, including the original central argument. -/
namespace ImbalancedChen.Part3.ActualYoungCriticalD20261110
noncomputable section
open Complex Matrix UpperHalfPlane Set
open scoped BigOperators MatrixGroups UpperHalfPlane
open ActualYoungDilationInverse20261110 ActualYoungCuspCoefficients20261110
open ActualCuspDenominatorClasses20261110 Gamma0DegeneracyMapSourceOnly

private theorem det_diff {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ℂ → Matrix ι ι ℂ)
    (s : ℂ) (ha : ∀ i j, DifferentiableAt ℂ (fun w => A w i j) s) :
    DifferentiableAt ℂ (fun w => (A w).det) s := by
  simp only [Matrix.det_apply']
  apply DifferentiableAt.fun_sum
  intro σ _
  exact (DifferentiableAt.fun_finsetProd (fun i _ => ha (σ i) i)).const_mul _

private theorem kernel_diff {q L : ℕ} (χ : DirichletCharacter ℂ q) (i j : Div L) (s : ℂ) :
    DifferentiableAt ℂ (fun w => kernelMatrix χ w L i j) s := by
  have h (a : ℕ) : DifferentiableAt ℂ (fun w => twist χ w a) s :=
    (((differentiableAt_id.neg).mul_const (Real.log (a : ℝ) : ℂ)).cexp).const_mul _
  exact (h _).mul (h _)

/-- Each original Young D-function now has an actual parameter continuation
to every 1/2+it, using Cramer's finite determinant, including q=1 and t=0.
The distinct possible pole at s=1 is excluded. -/
theorem criticalD_differentiable {q L : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hL : 0 < L) (j : Div L) (z : ℍ) (s : ℂ) (hs : 1/2 ≤ s.re) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (fun w => criticalD χ hL j w z) s := by
  classical
  have hK := kernel_det_ne_zero χ (by linarith : 0 < s.re) L hL
  let V := fun w (b : Div L) => ordinary χ w (degeneracyDiagonal (dilation hL b) (dilation hL b).pos • z)
  have hnum : DifferentiableAt ℂ (fun w => ((kernelMatrix χ w L).updateCol j (V w)).det) s := by
    apply det_diff
    intro i k
    by_cases he : k = j
    · subst k
      simpa only [Matrix.updateCol_self,V] using ordinary_differentiable χ _ s hs h1
    · simpa only [Matrix.updateCol_ne he] using kernel_diff χ i k s
  have hden := det_diff (fun w => kernelMatrix χ w L) s (fun i k => kernel_diff χ i k s)
  have hC : DifferentiableAt ℂ (levelFactor (q^2*L) (q*j.1)) s :=
    (differentiableAt_id.mul_const _).cexp
  have hC0 : levelFactor (q^2*L) (q*j.1) s ≠ 0 := Complex.exp_ne_zero _
  have hquot : DifferentiableAt ℂ (fun w =>
      ((kernelMatrix χ w L).updateCol j (V w)).det /
        ((kernelMatrix χ w L).det * levelFactor (q^2*L) (q*j.1) w)) s :=
    hnum.div (hden.mul hC) (mul_ne_zero hK hC0)
  simpa only [criticalD,Matrix.cramer_apply,V] using hquot


end
end ImbalancedChen.Part3.ActualYoungCriticalD20261110

namespace ImbalancedChen.Part3.ActualYoungCriticalCusps20261110
noncomputable section
open Complex UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups BigOperators
open ActualYoungCriticalD20261110 ActualYoungDilationInverse20261110
open ActualCuspDenominatorClasses20261110 NativeAllCuspEisenstein20261026b
open ActualCharacterCuspExpansion20261110
open private band_pos from ImbalancedChen.Part3ActualNativeSpatialContinuity
open private slot Slot.pos Slot.j from ImbalancedChen.Part3ActualNativeSpatialContinuity
open private fromBand from ImbalancedChen.Part3ActualNativeSpatialContinuity

theorem continuedDAt_differentiable {N q : ℕ} [NeZero q] [NeZero N] (χ : DirichletCharacter ℂ q)
    (f : Div N) (hd : q ∣ band N f.1) (z : ℍ) (s : ℂ) (hs : 1/2 ≤ s.re) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (fun w => continuedDAt χ f hd w z) s := by
  let S := slot (NeZero.pos q) f hd
  exact criticalD_differentiable χ (Slot.pos S) (Slot.j S) z s hs h1

private theorem fromBand_differentiable {N : ℕ} [NeZero N] (f : Div N)
    (ξ : DirichletCharacter ℂ (band N f.1)) (z : ℍ) (s : ℂ) (hs : 1/2 ≤ s.re) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (fun w => fromBand f ξ w z) s := by
  let : NeZero (band N f.1) := ⟨(band_pos f).ne'⟩
  let : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
  exact continuedDAt_differentiable ξ.primitiveCharacter f ξ.conductor_dvd_level z s hs h1

theorem parameterFamily_differentiable {N : ℕ} [NeZero N] (a : Parameters N)
    (z : ℍ) (s : ℂ) (hs : 1/2 ≤ s.re) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (fun w => parameterFamily a w z) s := by
  unfold parameterFamily
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro ξ _
  exact (fromBand_differentiable a.1 ξ z s hs h1).const_mul _

theorem all_cusps_critical (N : ℕ) [NeZero N] (a : NativeCusps N) (t : ℝ) (z : ℍ) :
    DifferentiableAt ℂ (fun s => cuspFamily N a s z) (1/2+Complex.I*t) := by
  apply parameterFamily_differentiable
  · simp [Complex.mul_re]
  · intro h
    have H := congrArg Complex.re h
    norm_num [Complex.mul_re] at H


end
end ImbalancedChen.Part3.ActualYoungCriticalCusps20261110
