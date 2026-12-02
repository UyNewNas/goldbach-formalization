import ImbalancedChen.Part3ImaginaryRadialL2Wronskian
import ImbalancedChen.Part3ImaginaryRadialInitialValueUniqueness
import ImbalancedChen.Part3ActualImaginaryKNonzero
import ImbalancedChen.Part3ActualKIBesselSolutions
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Actual imaginary-order radial K selection

The literal positive-axis K integral solves the native equation and is
square integrable at the right endpoint. A nonzero anchor and the native
zero Wronskian give proportional initial values and derivatives, and
initial-value uniqueness extends the proportionality over the full tail.
-/

namespace ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
open ImaginaryRadialCutoffEnergy20261026b ImaginaryRadialL2Wronskian20261026b
open ImaginaryRadialInitialValueUniqueness20261026b
open ComplexOrderKBridgeSourceOnly ComplexOrderKRadialRegularitySourceOnly
open ActualComplexKIBasis GeneralKRightEndpoint20261025a

private theorem imaginaryK_hasDerivAt (tau r : ℝ) :
    HasDerivAt (imaginaryK tau)
      (Real.exp r • deriv (complexOrderK ((tau : ℂ) * Complex.I)) (Real.exp r)) r := by
  have h := (actualK_positiveBesselSolution ((tau : ℂ) * Complex.I)
    (Real.exp r) (Real.exp_pos r)).1.scomp r (Real.hasDerivAt_exp r)
  exact h

private theorem imaginary_coefficient (tau r : ℝ) :
    ((Real.exp (2 * r) - tau^2 : ℝ) : ℂ) =
      (Real.exp r : ℂ)^2 + ((tau : ℂ) * Complex.I)^2 := by
  have he : Real.exp (2 * r) = (Real.exp r)^2 := by
    rw [show 2 * r = r + r by ring, Real.exp_add, pow_two]
  rw [he, mul_pow, Complex.I_sq]
  push_cast
  ring

/-- Actual second derivative in the native imaginary-order equation. -/
theorem imaginaryK_second_hasDerivAt (tau r : ℝ) :
    HasDerivAt (deriv (imaginaryK tau))
      (((Real.exp (2*r)-tau^2 : ℝ) : ℂ)*imaginaryK tau r) r := by
  have hfirst : deriv (imaginaryK tau) =
      fun s => Real.exp s • deriv (complexOrderK ((tau : ℂ) * Complex.I)) (Real.exp s) :=
    funext fun s => (imaginaryK_hasDerivAt tau s).deriv
  have hjet := actualK_positiveBesselSolution ((tau : ℂ) * Complex.I)
    (Real.exp r) (Real.exp_pos r)
  have hd := (Real.hasDerivAt_exp r).smul (hjet.2.1.scomp r (Real.hasDerivAt_exp r))
  rw [hfirst]
  convert hd using 1
  all_goals first | rfl | (
    simp only [Complex.real_smul, Function.comp_apply, imaginaryK, radialK]
    rw [imaginary_coefficient]
    linear_combination -hjet.2.2)

/-- The canonical reference solves the actual equation on every real tail. -/
theorem imaginaryK_tailSolution (tau R : ℝ) : TailSolution tau R (imaginaryK tau) := by
  intro r _
  exact ⟨(imaginaryK_hasDerivAt tau r).differentiableAt.hasDerivAt,
    imaginaryK_second_hasDerivAt tau r⟩

/-- Right-tail L² for the literal K integral. -/
theorem imaginaryK_memLp_two_positive (tau : ℝ) :
    MemLp (imaginaryK tau) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  radialK_memLp_two_Ioi ((tau : ℂ) * Complex.I)

private theorem scalar_imaginaryK_deriv (tau : ℝ) (c : ℂ) (r : ℝ) :
    deriv (fun s => c*imaginaryK tau s) r = c*deriv (imaginaryK tau) r :=
  ((imaginaryK_hasDerivAt tau r).differentiableAt.hasDerivAt.const_mul c).deriv

private theorem scalar_imaginaryK_tailSolution (tau R : ℝ) (c : ℂ) :
    TailSolution tau R (fun r => c*imaginaryK tau r) := by
  have hderiv : deriv (fun s => c*imaginaryK tau s) =
      fun s => c*deriv (imaginaryK tau) s := funext (scalar_imaginaryK_deriv tau c)
  intro r _
  constructor
  · rw [scalar_imaginaryK_deriv]
    exact (imaginaryK_hasDerivAt tau r).differentiableAt.hasDerivAt.const_mul c
  · rw [hderiv]
    convert (imaginaryK_second_hasDerivAt tau r).const_mul c using 1
    all_goals first | rfl | ring

/-- Exact canonical selection on the ORIGINAL entire ODE domain. A
native complex C2 solution of u''=(exp(2r)-tau^2)u which is L2 on r>R
is a unique constant multiple of the literal actual K_{i*tau}(exp r).
Neither derivative-L2 nor Wronskian vanishing nor a basis is a premise. -/
theorem L2_tail_solution_eq_unique_actualK {tau R : ℝ} {u : ℝ → ℂ}
    (hu : TailSolution tau R u)
    (hLu : MemLp u 2 (volume.restrict (Ioi R))) :
    ∃! c : ℂ, ∀ r : ℝ, R < r → u r = c*imaginaryK tau r := by
  let S := max R 0
  have hRS : R ≤ S := le_max_left _ _
  have h0S : 0 ≤ S := le_max_right _ _
  have huS : TailSolution tau S u := fun r hr => hu r (hRS.trans_lt hr)
  have hLuS : MemLp u 2 (volume.restrict (Ioi S)) :=
    hLu.mono_measure (Measure.restrict_mono
      (show Ioi S ⊆ Ioi R from fun r hr => hRS.trans_lt hr) le_rfl)
  have hLKS : MemLp (imaginaryK tau) 2 (volume.restrict (Ioi S)) :=
    (imaginaryK_memLp_two_positive tau).mono_measure (Measure.restrict_mono
      (show Ioi S ⊆ Ioi (0 : ℝ) from fun r hr => h0S.trans_lt hr) le_rfl)
  obtain ⟨a,ha,hKa⟩ := imaginaryK_nonzero_anchor tau S
  let c := u a/imaginaryK tau a
  have hjet := L2_tail_initial_jets_dependent (imaginaryK_tailSolution tau S) huS
    hLKS hLuS ha hKa
  have haR : R < a := hRS.trans_lt ha
  have hvalue : u a = (fun r => c*imaginaryK tau r) a := hjet.1
  have hderiv : deriv u a = deriv (fun r => c*imaginaryK tau r) a := by
    rw [scalar_imaginaryK_deriv]
    exact hjet.2
  have hrep := tail_initial_value_unique hu (scalar_imaginaryK_tailSolution tau R c)
    haR hvalue hderiv
  refine ⟨c,fun r hr => hrep hr,?_⟩
  intro d hd
  apply mul_right_cancel₀ hKa
  exact (hd a haR).symm.trans (hrep haR)

end
end ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b
