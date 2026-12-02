import ImbalancedChen.Part3ActualIncompleteResidualScalar
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Finite contour identity for the original physical Mellin Gram. -/
namespace ImbalancedChen.Part3.ActualIncompleteResidualContour20261110

noncomputable section
open Set Filter Topology MeasureTheory Matrix Complex UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups BigOperators Classical Interval
open ActualCharacterCuspExpansion20261110 ActualCriticalScatteringEntry20261110
open ActualResidualVolumeNormalization20261110
open OriginalFrameZeroSeedMellin20261027 Gamma0ActualConstantMode20261025a
open SmoothZeroHeightSeedProfiles20261026b NativeCuspCompactMellinSynthesis20261027
open ActualIncompleteEisensteinTransform20261110 ActualIncompleteEisensteinGram20261110
open ActualIncompleteMellinFactors20261110 CompactHeightMellinInversion20261027

open private scalar_regular from ImbalancedChen.Part3ActualIncompleteResidualScalar

private def regularPart (F : ℂ → ℂ) (r : ℂ) : ℂ → ℂ :=
  dslope (Function.update (fun s : ℂ => (s-1)*F s) 1 r) 1

private theorem regularPart_formula (F : ℂ → ℂ) (r : ℂ) {s : ℂ} (h : s ≠ 1) :
    regularPart F r s = F s-r/(s-1) := by
  rw [regularPart,dslope_of_ne _ h,slope_def_module,Function.update_of_ne h,Function.update_self,smul_eq_mul]
  field_simp [sub_ne_zero.mpr h]

private theorem regularPart_diff (F : ℂ → ℂ) (r : ℂ)
    (H : ∀ s : ℂ, 1/2 ≤ s.re → s ≠ 1 → DifferentiableAt ℂ F s)
    (R : Tendsto (fun s : ℂ => (s-1)*F s) (𝓝[≠] 1) (𝓝 r)) :
    DifferentiableOn ℂ (regularPart F r) {s : ℂ | 1/2 ≤ s.re} := by
  let D := {s : ℂ | 1/2 ≤ s.re}
  have nh : D ∈ 𝓝 (1 : ℂ) := Filter.mem_of_superset
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : (1/2 : ℝ) < (1 : ℂ).re))
    (fun w hw => show (1/2 : ℝ) ≤ w.re from (show (1/2 : ℝ) < w.re from hw).le)
  apply (Complex.differentiableOn_dslope nh).mpr
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff nh).mp
  refine ⟨?_,continuousAt_update_same.mpr R⟩
  intro s hs
  have hn : s ≠ 1 := hs.2
  apply (((differentiableAt_id.sub_const 1).mul (H s hs.1 hn)).congr_of_eventuallyEq _).differentiableWithinAt
  filter_upwards [isOpen_ne.mem_nhds hn] with u hu
  exact Function.update_of_ne hu _ _

def edge (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (ψ φ : SmoothHeightSeed) (T : ℝ) :=
  let U := regularPart (scalar N g h ψ φ) (residue N ψ φ)
  Complex.I * ((∫ x : ℝ in (1/2)..(3/2),U (verticalParameter x T)) -
    ∫ x : ℝ in (1/2)..(3/2),U (verticalParameter x (-T)))

private theorem rectangle (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (ψ φ : SmoothHeightSeed) (T : ℝ) :
    let U := regularPart (scalar N g h ψ φ) (residue N ψ φ)
    (∫ t : ℝ in (-T)..T,U (verticalParameter (3/2) t)) -
      (∫ t : ℝ in (-T)..T,U (verticalParameter (1/2) t)) = -edge N g h ψ φ T := by
  let U := regularPart (scalar N g h ψ φ) (residue N ψ φ)
  have HD : DifferentiableOn ℂ U {s : ℂ | 1/2 ≤ s.re} :=
    regularPart_diff _ _ (fun _ => scalar_regular N g h ψ φ) (scalar_pole N g h ψ φ)
  let R := ∫ t : ℝ in (-T)..T,U (verticalParameter (3/2) t)
  let L := ∫ t : ℝ in (-T)..T,U (verticalParameter (1/2) t)
  let A := ∫ x : ℝ in (1/2)..(3/2),U (verticalParameter x T)
  let B := ∫ x : ℝ in (1/2)..(3/2),U (verticalParameter x (-T))
  have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn U (⟨1/2,-T⟩ : ℂ) (⟨3/2,T⟩ : ℂ)
    (HD.mono (fun z hz => (show z.re ∈ [[(1/2 : ℝ),3/2]] from hz.1).1.trans' (by norm_num)))
  have J : B-A+Complex.I*R-Complex.I*L = 0 := by
    simpa only [A,B,R,L,verticalParameter,Complex.real_smul,smul_eq_mul] using H
  have X : Complex.I*(R-L) = A-B := by linear_combination J
  change R-L = -(Complex.I*(A-B))
  rw [← X,← mul_assoc,Complex.I_mul_I,neg_one_mul,neg_neg]


private theorem pole_kernel (t : ℝ) :
    (verticalParameter (3/2) t-1)⁻¹-(verticalParameter (1/2) t-1)⁻¹ =
      (((((1/2 : ℝ)^2+t^2)⁻¹ : ℝ)) : ℂ) := by
  have A : verticalParameter (3/2) t-1 = (⟨1/2,t⟩ : ℂ) := by
    apply Complex.ext <;> norm_num [verticalParameter,Complex.mul_re,Complex.mul_im]
  have B : verticalParameter (1/2) t-1 = (⟨-(1/2),t⟩ : ℂ) := by
    apply Complex.ext <;> norm_num [verticalParameter,Complex.mul_re,Complex.mul_im]
  have ha : Complex.normSq (⟨1/2,t⟩ : ℂ) = (1/2 : ℝ)^2+t^2 := by rw [Complex.normSq_apply]; ring
  have hb : Complex.normSq (⟨-(1/2),t⟩ : ℂ) = (1/2 : ℝ)^2+t^2 := by rw [Complex.normSq_apply]; ring
  rw [A,B]
  apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im,Complex.inv_re,Complex.inv_im,
    Complex.ofReal_re,Complex.ofReal_im,ha,hb] <;> ring

private theorem vertical_regular (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (ψ φ : SmoothHeightSeed)
    (c : ℝ) (hc : 1/2 ≤ c) (hn : c ≠ 1) (T : ℝ) :
    let r := residue N ψ φ
    (∫ t : ℝ in (-T)..T,regularPart (scalar N g h ψ φ) r (verticalParameter c t)) =
      (∫ t : ℝ in (-T)..T,gramIntegrand N g h ψ φ c t) -
        r*(∫ t : ℝ in (-T)..T,(verticalParameter c t-1)⁻¹) := by
  have hne (t : ℝ) : verticalParameter c t ≠ 1 := fun E => hn (by
    simpa only [verticalParameter_re,Complex.one_re] using congrArg Complex.re E)
  have V : Continuous (verticalParameter c) := by unfold verticalParameter; fun_prop
  have C : Continuous (gramIntegrand N g h ψ φ c) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have he : gramIntegrand N g h ψ φ c = scalar N g h ψ φ ∘ verticalParameter c :=
      funext (fun v => (scalar_on_line N g h ψ φ c v).symm)
    rw [he]
    exact (scalar_regular N g h ψ φ (by simpa using hc) (hne t)).continuousAt.comp V.continuousAt
  have K : Continuous (fun t : ℝ => (verticalParameter c t-1)⁻¹) :=
    (V.sub continuous_const).inv₀ (fun t => sub_ne_zero.mpr (hne t))
  calc
    _ = ∫ t : ℝ in (-T)..T,gramIntegrand N g h ψ φ c t-residue N ψ φ*(verticalParameter c t-1)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro t _
      change regularPart (scalar N g h ψ φ) (residue N ψ φ) (verticalParameter c t) =
        gramIntegrand N g h ψ φ c t - residue N ψ φ*(verticalParameter c t-1)⁻¹
      rw [regularPart_formula _ _ (hne t),scalar_on_line,div_eq_mul_inv]
    _ = _ := by
      rw [intervalIntegral.integral_sub (C.intervalIntegrable _ _) ((K.const_mul _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]

/-- Exact finite-height flux across the two vertical lines, with the
closed-contour pole kernel evaluated. No condition on horizontal growth
enters the finite rectangle. -/
theorem finite_contour (N : ℕ) [NeZero N] (g h : SL(2,ℤ)) (ψ φ : SmoothHeightSeed) (T : ℝ) :
    edge N g h ψ φ T =
      (∫ t : ℝ in (-T)..T,gramIntegrand N g h ψ φ (1/2) t) -
      (∫ t : ℝ in (-T)..T,gramIntegrand N g h ψ φ (3/2) t) +
      residue N ψ φ * (4*(Real.arctan (2*T) : ℂ)) := by
  have H := rectangle N g h ψ φ T
  dsimp only at H
  rw [vertical_regular N g h ψ φ (3/2) (by norm_num) (by norm_num),
    vertical_regular N g h ψ φ (1/2) le_rfl (by norm_num)] at H
  have K (c : ℝ) (hc : c ≠ 1) : Continuous (fun t : ℝ => (verticalParameter c t-1)⁻¹) := by
    apply (show Continuous (fun t : ℝ => verticalParameter c t-1) by unfold verticalParameter; fun_prop).inv₀
    intro t
    apply sub_ne_zero.mpr
    intro E
    exact hc (by simpa using congrArg Complex.re E)
  have J : (∫ t : ℝ in (-T)..T,(verticalParameter (3/2) t-1)⁻¹) -
      (∫ t : ℝ in (-T)..T,(verticalParameter (1/2) t-1)⁻¹) = 4*(Real.arctan (2*T) : ℂ) := by
    rw [← intervalIntegral.integral_sub ((K _ (by norm_num)).intervalIntegrable _ _)
      ((K _ (by norm_num)).intervalIntegrable _ _)]
    simp_rw [pole_kernel]
    rw [intervalIntegral.integral_ofReal,integral_inv_sq_add_sq (by norm_num : (1/2 : ℝ) ≠ 0)]
    rw [show T/(1/2 : ℝ) = 2*T by ring,show -T/(1/2 : ℝ) = -(2*T) by ring,Real.arctan_neg]
    push_cast
    ring
  linear_combination H + residue N ψ φ * J

end
end ImbalancedChen.Part3.ActualIncompleteResidualContour20261110
