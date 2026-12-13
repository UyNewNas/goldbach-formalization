import ImbalancedChen.F043V4CapSmoothCut
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! F043.9.rev1: uniform weighted ordinary derivatives of the explicit
original-slot cutoff. The Euler expansion is a separate finite-algebra
obligation; no Mellin theorem is assumed here. -/
namespace ImbalancedChen.Part3.F043V4
noncomputable section
open Filter Set
open scoped Topology ContDiff

theorem capProfile_iteratedDeriv_bound (j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ Set.Icc (0:ℝ) 1,
      |iteratedDeriv j Real.smoothTransition y| ≤ C := by
  have hcont : Continuous (iteratedDeriv j Real.smoothTransition) :=
    ContDiff.continuous_iteratedDeriv j (Real.smoothTransition.contDiff : ContDiff ℝ j Real.smoothTransition) (by simp)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max 1 C,le_max_left _ _,fun y hy => ?_⟩
  exact (by simpa only [Real.norm_eq_abs] using hC y hy :
    |iteratedDeriv j Real.smoothTransition y| ≤ C).trans (le_max_right _ _)

/-- Exact affine rescaling: the original cap radius is never a
coordinate in the HB factor list. -/
theorem capSmoothCut_iteratedDeriv (j : ℕ) (R d x : ℝ) :
    iteratedDeriv j (capSmoothCut R d) x =
      (-1/(2*d))^j *
        iteratedDeriv j Real.smoothTransition ((R+d-x)/(2*d)) := by
  let a : ℝ := (R+d)/(2*d)
  let b : ℝ := -1/(2*d)
  let g : ℝ → ℝ := fun y => Real.smoothTransition (a+y)
  have hg : ContDiff ℝ j g :=
    Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)
  have haff (y : ℝ) : a+b*y=(R+d-y)/(2*d) := by
    dsimp [a,b]
    ring
  have he : capSmoothCut R d = fun y => g (b*y) := by
    funext y
    unfold capSmoothCut g
    rw [haff]
  have hshift : iteratedDeriv j g =
      fun y => iteratedDeriv j Real.smoothTransition (a+y) := by
    exact iteratedDeriv_comp_const_add j Real.smoothTransition a
  rw [he,iteratedDeriv_comp_const_mul hg,hshift]
  change b^j * iteratedDeriv j Real.smoothTransition (a+b*x) =
    b^j * iteratedDeriv j Real.smoothTransition ((R+d-x)/(2*d))
  rw [haff]

theorem capSmoothCut_iteratedDeriv_zero_outside (j : ℕ) (hj : 0<j)
    (R d x : ℝ) (hd : 0<d) (hx : x<R-d ∨ R+d<x) :
    iteratedDeriv j (capSmoothCut R d) x=0 := by
  obtain ⟨hlo,hhi,_⟩ := capSmoothCut_properties R d hd
  rcases hx with h|h
  · have he : capSmoothCut R d =ᶠ[𝓝 x] (fun _ : ℝ => (1:ℝ)) := by
      filter_upwards [gt_mem_nhds h] with y hy
      exact hlo y hy.le
    rw [he.iteratedDeriv_eq j]
    rw [iteratedDeriv_const, if_neg (Nat.ne_of_gt hj)]
  · have he : capSmoothCut R d =ᶠ[𝓝 x] (fun _ : ℝ => (0:ℝ)) := by
      filter_upwards [lt_mem_nhds h] with y hy
      exact hhi y hy.le
    rw [he.iteratedDeriv_eq j]
    rw [iteratedDeriv_const, if_neg (Nat.ne_of_gt hj)]

/-- Uniform in the positive ORIGINAL radius R. All losses are powers
of the relative width, with a constant depending only on j. -/
theorem capSmoothCut_weightedDeriv_bound (j : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∀ R Δ x : ℝ, 0<R → 0<Δ → Δ≤1/2 →
      |x^j * iteratedDeriv j (capSmoothCut R (R*Δ)) x| ≤ C/Δ^j := by
  obtain ⟨C,hC,hprof⟩ := capProfile_iteratedDeriv_bound j
  refine ⟨C,hC,?_⟩
  intro R Δ x hR hΔ hΔhi
  have hd : 0<R*Δ := mul_pos hR hΔ
  have hC0 : 0≤C := zero_le_one.trans hC
  by_cases hj : j=0
  · subst j
    obtain ⟨_,_,hχ⟩ := capSmoothCut_properties R (R*Δ) hd
    have hx := hχ x
    simpa [abs_of_nonneg hx.1] using hx.2.trans hC
  by_cases hx : x∈Set.Icc (R-R*Δ) (R+R*Δ)
  · have hsmall : R*Δ≤R/2 := by
      have h := mul_le_mul_of_nonneg_left hΔhi hR.le
      linarith
    have hx0 : 0≤x := by linarith [hx.1]
    have h2 : 0<2*(R*Δ) := by positivity
    have hy : (R+R*Δ-x)/(2*(R*Δ))∈Set.Icc (0:ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith [hx.2]) h2.le
      · apply (div_le_one h2).mpr
        linarith [hx.1]
    have hratio : x/(2*(R*Δ))≤1/Δ := by
      apply (div_le_iff₀ h2).mpr
      have he : (1/Δ)*(2*(R*Δ))=2*R := by field_simp [hΔ.ne'] <;> ring
      rw [he]
      linarith [hx.2]
    have hratio0 : 0≤x/(2*(R*Δ)) := div_nonneg hx0 h2.le
    have hpow := pow_le_pow_left₀ hratio0 hratio j
    rw [capSmoothCut_iteratedDeriv,abs_mul,abs_mul,abs_pow,abs_pow,
      abs_of_nonneg hx0,abs_div,abs_neg,abs_one,abs_of_pos h2,
      ← mul_assoc,← mul_pow]
    have he : x*(1/(2*(R*Δ)))=x/(2*(R*Δ)) := by ring
    rw [he]
    calc
      _ ≤ (x/(2*(R*Δ)))^j*C :=
        mul_le_mul_of_nonneg_left (hprof _ hy) (pow_nonneg hratio0 _)
      _ ≤ (1/Δ)^j*C := mul_le_mul_of_nonneg_right hpow hC0
      _ = _ := by rw [div_pow,one_pow]; ring
  · have hout : x<R-R*Δ ∨ R+R*Δ<x := by
      by_contra! hh
      exact hx ⟨hh.1,hh.2⟩
    rw [capSmoothCut_iteratedDeriv_zero_outside j (Nat.pos_of_ne_zero hj) R (R*Δ) x hd hout,
      mul_zero,abs_zero]
    exact div_nonneg hC0 (pow_nonneg hΔ.le _)

#print axioms capProfile_iteratedDeriv_bound
#print axioms capSmoothCut_iteratedDeriv
#print axioms capSmoothCut_iteratedDeriv_zero_outside
#print axioms capSmoothCut_weightedDeriv_bound
end
end ImbalancedChen.Part3.F043V4
