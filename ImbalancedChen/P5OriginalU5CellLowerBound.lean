import ImbalancedChen.P5OriginalU5LowerSieveChord
import ImbalancedChen.P5OriginalU5PairMesh

/-! An affine ordinary query and a closed-table correction give an
integral lower bound on each actual U5 mesh cell. -/

namespace ImbalancedChen.P5OriginalU5CellLowerBound

noncomputable section

open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary P5OriginalU5PairMesh
open scoped BigOperators

private abbrev weight (x : Fin 2 → ℝ) : ℝ := ∏ i, 1 / x i

def mass (m : ℕ) (p : Index m) : ℝ := ∫ x in cell m p, weight x
def firstMoment (m : ℕ) (p : Index m) : ℝ := ∫ x in cell m p, x 0 * weight x
def secondMoment (m : ℕ) (p : Index m) : ℝ := ∫ x in cell m p, x 1 * weight x

private theorem weighted_integrable {m : ℕ} (hm : 0 < m) (p : Index m)
    {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    IntegrableOn (fun x => g x * weight x) (cell m p) := by
  have hw : ContinuousOn weight closedTriangle := by
    apply continuousOn_finsetProd
    intro i _
    apply continuousOn_const.div (continuous_apply i).continuousOn
    intro x hx
    exact ((show 0 < a by norm_num [a]).trans_le (hx.1 i (mem_univ _)).1).ne'
  exact ((hg.continuousOn.mul hw).integrableOn_compact isCompact_closedTriangle).mono_set
    ((cell_subset_triangle hm p).trans triangle_subset_closedTriangle)

theorem affine_weighted_integral {m : ℕ} (hm : 0 < m) (p : Index m) (c b d : ℝ) :
    (∫ x in cell m p, (c + b * x 0 + d * x 1) * weight x) =
      c * mass m p + b * firstMoment m p + d * secondMoment m p := by
  have hc := weighted_integrable hm p
    (show Continuous (fun _ : Fin 2 → ℝ => c) from continuous_const)
  have h₀ := (weighted_integrable hm p (continuous_apply 0)).const_mul b
  have h₁ := (weighted_integrable hm p (continuous_apply 1)).const_mul d
  have he₀ := integral_add hc h₀
  have he₁ := integral_add (hc.add h₀) h₁
  simp only [Pi.add_apply] at he₀ he₁
  simp only [add_mul, mul_assoc, mass, firstMoment, secondMoment]
  rw [he₁, he₀, integral_const_mul, integral_const_mul, integral_const_mul]

/-- The exact affine moment in the two endpoint coefficients gives the
ordinary contribution. The H248 contribution uses the same cell mass. -/
theorem cell_integral_ge_of_affine_chord {m : ℕ} (hm : 0 < m) {p : Index m}
    {c b d lo hi fLo fHi v top : ℝ} (hlo : 2 ≤ lo) (hhi : lo < hi)
    (hquery : ∀ x ∈ cell m p, c + b * x 0 + d * x 1 ∈ Icc lo hi ∧
      c + b * x 0 + d * x 1 ≤ argument x)
    (hfl : fLo ≤ thirdTailLowerFactor lo) (hfh : fHi ≤ thirdTailLowerFactor hi)
    (hv : 0 ≤ v) (hfloor : ∀ x ∈ cell m p, v ≤ adoptedH248Floor (argument x))
    (hTop : ∀ x ∈ cell m p, residual x ≤ top) :
    let M := mass m p
    let J := c * M + b * firstMoment m p + d * secondMoment m p
    (4 / a) * ((fLo * (hi * M - J) + fHi * (J - lo * M)) / (hi - lo)) + (4 * v / top) * M ≤
      ∫ x in cell m p, canonicalKernel adoptedH248Floor x * weight x := by
  let k := (4 / a) * (fHi - fLo) / (hi - lo)
  let e := (4 / a) * fLo + k * (c - lo) + 4 * v / top
  have hleft : IntegrableOn (fun x => (e + (k * b) * x 0 + (k * d) * x 1) * weight x)
      (cell m p) := by
    apply weighted_integrable hm p
    fun_prop
  have hcanonical : IntegrableOn (fun x => canonicalKernel adoptedH248Floor x * weight x) triangle := by
    apply integrableOn_adoptedH248Kernel.congr_fun _ measurableSet_triangle
    intro x hx
    change kernel adoptedH248Floor x * weight x = canonicalKernel adoptedH248Floor x * weight x
    rw [kernel_eq_canonical hx]
  calc
    _ = ∫ x in cell m p, (e + (k * b) * x 0 + (k * d) * x 1) * weight x := by
      rw [affine_weighted_integral hm]
      dsimp only [e, k]
      field_simp [sub_ne_zero.mpr hhi.ne']
      ring
    _ ≤ _ := by
      apply setIntegral_mono_on hleft (hcanonical.mono_set (cell_subset_triangle hm p))
        (measurableSet_cell m p)
      intro x hx
      have htriangle := cell_subset_triangle hm p hx
      have hweight : 0 ≤ weight x := by
        apply Finset.prod_nonneg
        intro i _
        exact one_div_nonneg.mpr ((show 0 ≤ a by norm_num [a]).trans
          ((triangle_subset_closedTriangle htriangle).1 i (mem_univ _)).1)
      have hbound := adopted_kernel_ge_of_lower_sieve_chord htriangle hlo hhi
        (hquery x hx).1 (hquery x hx).2 hfl hfh hv (hfloor x hx) (hTop x hx)
      apply mul_le_mul_of_nonneg_right _ hweight
      calc
        e + (k * b) * x 0 + (k * d) * x 1 =
            (4 / a) * (fLo + (c + b * x 0 + d * x 1 - lo) / (hi - lo) * (fHi - fLo)) +
              4 * v / top := by
          dsimp only [e, k]
          simp only [div_eq_mul_inv]
          ring
        _ ≤ _ := hbound

end

end ImbalancedChen.P5OriginalU5CellLowerBound
