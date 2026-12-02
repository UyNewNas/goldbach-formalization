import ImbalancedChen.Part3ActualCompletedPrincipalCurveMeans
import ImbalancedChen.Part3ActualYoungCramerExpansion
import ImbalancedChen.Part3ActualYoungOrdinaryParameter
import Mathlib.Analysis.Meromorphic.Order

/-! Parameter regularity after testing the actual Young inverses on a
compact observation path. The finite class coefficients stay inside the
original dilation system, including its level and determinant factors. -/
namespace ImbalancedChen.Part3.ActualNativeHorocycleParameter20261110

noncomputable section
open Set Complex Matrix UpperHalfPlane MeasureTheory
open scoped BigOperators MatrixGroups UpperHalfPlane
open ActualCompletedCurveMeans20261110 ActualCharacterCriticalFamily20261110
open ActualCriticalCuspEvaluation20261110
open ActualYoungCriticalCusps20261110 ActualYoungCriticalD20261110
open ActualYoungDilationInverse20261110 ActualYoungCuspCoefficients20261110
open ActualYoungCriticalProjection20261110
open ActualCuspDenominatorClasses20261110 ActualCharacterCuspExpansion20261110
open Gamma0DegeneracyMapSourceOnly CompletedActualEisensteinIdentity20261025a
open private slot band_pos fromBand from ImbalancedChen.Part3ActualNativeSpatialContinuity
open private Slot.pos Slot.j from ImbalancedChen.Part3ActualNativeSpatialContinuity

private structure Regular (f : ℂ → ℂ) : Prop where
  merom : MeromorphicOn f ({0,1} : Set ℂ)ᶜ
  deriv : ∀ s : ℂ, 1/2 ≤ s.re → s ≠ 1 → DifferentiableAt ℂ f s

private theorem Regular.of_analytic {f : ℂ → ℂ} (H : AnalyticOnNhd ℂ f ({0,1} : Set ℂ)ᶜ) :
    Regular f := by
  refine ⟨fun s h => (H s h).meromorphicAt,?_⟩
  intro s hs h1
  have h0 : s ≠ 0 := by
    intro e
    norm_num [e] at hs
  exact (H s (by simpa using And.intro h0 h1)).differentiableAt

private theorem Regular.entire {f : ℂ → ℂ} (H : Differentiable ℂ f) : Regular f :=
  ⟨fun s _ => ((analyticOnNhd_univ_iff_differentiable.mpr H) s (mem_univ _)).meromorphicAt,
    fun s _ _ => H s⟩

private theorem Regular.constant (c : ℂ) : Regular (fun _ : ℂ => c) :=
  Regular.entire (differentiable_const c)

private theorem Regular.mul {f g : ℂ → ℂ} (F : Regular f) (G : Regular g) :
    Regular (fun s => f s*g s) :=
  ⟨F.merom.fun_mul G.merom,fun s h h1 => (F.deriv s h h1).mul (G.deriv s h h1)⟩

private theorem Regular.div {f g : ℂ → ℂ} (F : Regular f) (G : Regular g)
    (hg : ∀ s : ℂ, 1/2 ≤ s.re → s ≠ 1 → g s ≠ 0) : Regular (fun s => f s/g s) :=
  ⟨F.merom.fun_div G.merom,fun s h h1 => (F.deriv s h h1).div (G.deriv s h h1) (hg s h h1)⟩

private theorem Regular.sum {ι : Type*} [Fintype ι] {F : ι → ℂ → ℂ}
    (H : ∀ i, Regular (F i)) : Regular (fun s => ∑ i, F i s) :=
  ⟨MeromorphicOn.fun_sum (fun i => (H i).merom),fun s h h1 =>
    DifferentiableAt.fun_sum (fun i _ => (H i).deriv s h h1)⟩

private theorem Regular.det {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ}
    (H : ∀ i j, Regular (fun s => A s i j)) : Regular (fun s => (A s).det) := by
  simp only [Matrix.det_apply']
  apply Regular.sum
  intro σ
  apply (Regular.constant _).mul
  exact ⟨MeromorphicOn.fun_prod (fun i _ => (H (σ i) i).merom),fun s h h1 =>
    DifferentiableAt.fun_finsetProd (fun i _ => (H (σ i) i).deriv s h h1)⟩

private theorem reciprocal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Regular (fun s : ℂ => reciprocalL χ (2*s)) := by
  have hL : Meromorphic (reciprocalL χ) := by
    have hM {f : ℂ → ℂ} (hd : Differentiable ℂ f) : Meromorphic f :=
      fun u => ((analyticOnNhd_univ_iff_differentiable.mpr hd) u (mem_univ u)).meromorphicAt
    by_cases H : χ = 1
    · have he : reciprocalL χ = fun u : ℂ =>
          (u - 1) / DirichletCharacter.LFunctionTrivChar₁ q u := by
        funext u
        rw [reciprocalL, if_pos H]
      rw [he]
      exact (hM (differentiable_id.sub_const (1 : ℂ))).fun_div
        (hM (DirichletCharacter.differentiable_LFunctionTrivChar₁ q))
    · have he : reciprocalL χ = fun u : ℂ => (χ.LFunction u)⁻¹ := by
        funext u
        rw [reciprocalL, if_neg H]
      rw [he]
      have hd : Differentiable ℂ χ.LFunction :=
        fun u => DirichletCharacter.differentiableAt_LFunction χ u (.inr H)
      exact fun u => ((analyticOnNhd_univ_iff_differentiable.mpr hd) u (mem_univ u)).meromorphicAt.inv
  refine ⟨fun s _ => (hL (2*s)).comp_analyticAt (by fun_prop),?_⟩
  intro s hs _
  have h₂ : 1 ≤ (2*s).re := by simp [Complex.mul_re]; linarith
  exact (reciprocalL_differentiableAt χ _ h₂).comp s (differentiableAt_id.const_mul 2)

private theorem powerReg (c : ℂ) (hc : c ≠ 0) : Regular (fun s : ℂ => c^s) :=
  Regular.entire (fun _ => differentiableAt_id.const_cpow (.inl hc))

private theorem factor_principal : Regular (fun s : ℂ =>
    (Real.pi : ℂ)^s/Complex.Gamma s * reciprocalL (1 : DirichletCharacter ℂ 1) (2*s)) := by
  have H := ((powerReg _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).mul
    (Regular.entire Complex.differentiable_one_div_Gamma)).mul (reciprocal (1 : DirichletCharacter ℂ 1))
  simpa only [div_eq_mul_inv,one_mul] using H

private theorem factor_character {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Regular (uncompletionFactor χ) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpow := (powerReg _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).div (powerReg _ hq)
    (fun s _ _ => Complex.cpow_ne_zero_iff.mpr (.inl hq))
  have H := (((hpow.mul (Regular.constant (ActualCharacterPoissonRows20261110.gauss χ))).mul
    (Regular.entire Complex.differentiable_one_div_Gamma)).mul (reciprocal (χ^2)))
  change Regular (fun s => uncompletionFactor χ s)
  simpa only [uncompletionFactor,div_eq_mul_inv,one_mul] using H

private theorem ordinary_spatial {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    Continuous (ordinary χ s) := by
  change Continuous (fun z => ordinary χ s z)
  by_cases h : q = 1
  · simpa only [ordinary,if_pos h,principalOrdinary] using
      (completed_principal_spatial s).const_mul ((Real.pi : ℂ)^s/Complex.Gamma s *
        reciprocalL (1 : DirichletCharacter ℂ 1) (2*s))
  · simpa only [ordinary,if_neg h,primitiveFamily] using
      (completed_character_spatial_all χ s).const_mul (uncompletionFactor χ s)

private theorem ordinary_mean {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (Z : ℝ → ℍ) (hZ : Continuous Z) : Regular (curveMean Z (ordinary χ)) := by
  by_cases h : q = 1
  · have he : curveMean Z (ordinary χ) = fun s =>
        ((Real.pi : ℂ)^s / Complex.Gamma s * reciprocalL (1 : DirichletCharacter ℂ 1) (2*s)) *
          curveMean Z completedActualEisenstein s := by
      funext s
      simp only [curveMean,ordinary,if_pos h,principalOrdinary,intervalIntegral.integral_const_mul]
    rw [he]
    exact factor_principal.mul (Regular.of_analytic (principal_curve_analytic Z hZ))
  · have he : curveMean Z (ordinary χ) = fun s =>
        uncompletionFactor χ s * curveMean Z (completedFamily χ) s := by
      funext s
      simp only [curveMean,ordinary,if_neg h,primitiveFamily,intervalIntegral.integral_const_mul]
    rw [he]
    exact (factor_character χ).mul (Regular.entire (character_curve_entire χ Z hZ))

private theorem coefficient_reg {q L : ℕ} (χ : DirichletCharacter ℂ q) (hL : 0 < L) (j b : Div L) :
    Regular (fun s => dilationCoefficient χ s j b) := by
  classical
  let A := fun s => kernelMatrix χ s L
  have hE (i k : Div L) : Regular (fun s => A s i k) := by
    have ht (n : ℕ) : Regular (fun s => twist χ s n) :=
      Regular.entire (fun s => (((differentiableAt_id.neg).mul_const (Real.log (n : ℝ) : ℂ)).cexp).const_mul _)
    exact (ht _).mul (ht _)
  have hU (i k : Div L) : Regular (fun s => ((A s).updateRow b (Pi.single j 1)) i k) := by
    by_cases e : i = b
    · subst i
      simpa only [Matrix.updateRow_self] using Regular.constant (Pi.single (M := fun _ : Div L => ℂ) j 1 k)
    · simpa only [Matrix.updateRow_ne e] using hE i k
  have H := (Regular.det hU).div ((Regular.det hE).mul
    (Regular.entire (f := levelFactor (q^2*L) (q*j.1)) (fun _ => (differentiableAt_id.mul_const _).cexp)))
    (fun s h _ => mul_ne_zero (kernel_det_ne_zero χ (by linarith) L hL) (Complex.exp_ne_zero _))
  simpa only [dilationCoefficient,Matrix.adjugate_apply,A] using H

private theorem dilate_cont (d : ℕ+) : Continuous (fun z : ℍ => degeneracyDiagonal d d.pos • z) := by
  change Continuous (fun z : ℍ => Matrix.SpecialLinearGroup.mapGL ℝ (degeneracyDiagonal d d.pos) • z)
  exact continuous_const_smul _

private theorem finite_mean {ι : Type*} [Fintype ι] {F : ι → ℂ → ℍ → ℂ} (c : ι → ℂ → ℂ)
    (Z : ℝ → ℍ) (hZ : Continuous Z) (H : ∀ i s, Continuous (F i s)) :
    curveMean Z (fun s z => ∑ i, c i s*F i s z) = fun s => ∑ i, c i s*curveMean Z (F i) s := by
  funext s
  have hi (i : ι) : IntervalIntegrable (fun x : ℝ => c i s * F i s (Z x)) volume 0 1 :=
    (((H i s).comp hZ).const_mul (c i s)).intervalIntegrable 0 1
  change (∫ x in (0 : ℝ)..1, ∑ i, c i s * F i s (Z x)) =
    ∑ i, c i s * ∫ x in (0 : ℝ)..1, F i s (Z x)
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun i x => c i s * F i s (Z x)) (fun i _ => hi i)]
  simp only [intervalIntegral.integral_const_mul]

private theorem D_spatial {q L : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hL : 0 < L) (j : Div L) (s : ℂ) : Continuous (criticalD χ hL j s) := by
  have he := funext (D_as_dilations χ hL j s)
  rw [he]
  exact continuous_finsetSum _ (fun b _ => ((ordinary_spatial χ s).comp
    (dilate_cont (dilation hL b))).const_mul _)

private theorem D_mean {q L : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hL : 0 < L) (j : Div L) (Z : ℝ → ℍ) (hZ : Continuous Z) : Regular (curveMean Z (criticalD χ hL j)) := by
  have H : criticalD χ hL j = fun s z =>
      ∑ b : Div L, dilationCoefficient χ s j b*dilationFunction χ hL b s z :=
    funext (fun s => funext (D_as_dilations χ hL j s))
  rw [H, finite_mean (F := dilationFunction χ hL) (fun b s => dilationCoefficient χ s j b)
    Z hZ (fun b s => (ordinary_spatial χ s).comp (dilate_cont (dilation hL b)))]
  apply Regular.sum
  intro b
  exact (coefficient_reg χ hL j b).mul (ordinary_mean χ _ ((dilate_cont (dilation hL b)).comp hZ))

private theorem native_mean (N : ℕ) [NeZero N] (a : NativeCusps N)
    (Z : ℝ → ℍ) (hZ : Continuous Z) : Regular (curveMean Z (cuspFamily N a)) := by
  classical
  change Regular (curveMean Z (parameterFamily ((youngCuspEquiv N).symm a)))
  generalize (youngCuspEquiv N).symm a = p
  rcases p with ⟨f,u⟩
  let : NeZero (band N f.1) := ⟨(band_pos f).ne'⟩
  let scale : ℂ := ((band N f.1).totient : ℂ)⁻¹
  let J := fun (ξ : DirichletCharacter ℂ (band N f.1)) => ξ ((-(u : ZMod (band N f.1)))⁻¹)
  have Hslot (ξ : DirichletCharacter ℂ (band N f.1)) :
      ∃ (L : ℕ) (hL : 0 < L) (j : Div L),
        letI : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
        fromBand f ξ = criticalD ξ.primitiveCharacter hL j := by
    let : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
    let S := slot (NeZero.pos ξ.conductor) f ξ.conductor_dvd_level
    exact ⟨_, Slot.pos S, Slot.j S, rfl⟩
  have HC (ξ : DirichletCharacter ℂ (band N f.1)) (s : ℂ) :
      Continuous (fromBand f ξ s) := by
    obtain ⟨L, hL, j, h⟩ := Hslot ξ
    let : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
    rw [h]
    exact D_spatial ξ.primitiveCharacter hL j s
  have hPoint : parameterFamily ⟨f,u⟩ = fun s z => scale *
      ∑ ξ : DirichletCharacter ℂ (band N f.1), J ξ * fromBand f ξ s z := rfl
  have hFinite := finite_mean (F := fun ξ => fromBand f ξ) (fun ξ _ => J ξ) Z hZ HC
  have HE : curveMean Z (parameterFamily ⟨f,u⟩) = fun s => scale *
      ∑ ξ : DirichletCharacter ℂ (band N f.1), J ξ * curveMean Z (fromBand f ξ) s := by
    rw [hPoint]
    funext s
    change (∫ x in (0 : ℝ)..1, scale *
        ∑ ξ : DirichletCharacter ℂ (band N f.1), J ξ * fromBand f ξ s (Z x)) = _
    rw [intervalIntegral.integral_const_mul]
    exact congrArg (fun w : ℂ => scale * w) (congrFun hFinite s)
  rw [HE]
  apply (Regular.constant scale).mul
  apply Regular.sum
  intro ξ
  apply (Regular.constant (J ξ)).mul
  obtain ⟨L, hL, j, h⟩ := Hslot ξ
  let : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
  rw [h]
  exact D_mean ξ.primitiveCharacter hL j Z hZ

/-- Meromorphy of the literal compact path integral on the common
pole-excluded plane and genuine full-complex differentiability at every
regular point on the closed right half-plane Re(s) ≥ 1/2. -/
theorem native_curve_regularity (N : ℕ) [NeZero N] (a : NativeCusps N)
    (Z : ℝ → ℍ) (hZ : Continuous Z) :
    MeromorphicOn (curveMean Z (cuspFamily N a)) ({0,1} : Set ℂ)ᶜ ∧
      ∀ s : ℂ, 1/2 ≤ s.re → s ≠ 1 → DifferentiableAt ℂ (curveMean Z (cuspFamily N a)) s :=
  ⟨(native_mean N a Z hZ).merom,(native_mean N a Z hZ).deriv⟩

end
end ImbalancedChen.Part3.ActualNativeHorocycleParameter20261110
