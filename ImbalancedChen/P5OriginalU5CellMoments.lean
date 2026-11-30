import ImbalancedChen.P5OriginalU5PairMesh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact logarithmic cell moments for the U5 pair mesh

On the diagonal the inner interval is strict at the smaller coordinate.
These are the weighted mass and both affine moments of the actual cells.
-/

namespace ImbalancedChen.P5OriginalU5CellMoments

open Set MeasureTheory
open P5OriginalU5PairMesh
open scoped BigOperators

noncomputable section

def logRatio (m : ℕ) (i : Fin m) : ℝ :=
  Real.log (endpoint m (i.val + 1) / endpoint m i.val)

def intervalWidth (m : ℕ) (i : Fin m) : ℝ :=
  endpoint m (i.val + 1) - endpoint m i.val

private theorem endpoint_pos {m : ℕ} (hm : 0 < m) (i : Fin m) :
    0 < endpoint m i.val :=
  (show 0 < Part5OriginalUpsilon5CausalDictionary.a by
    norm_num [Part5OriginalUpsilon5CausalDictionary.a]).trans_le (endpoint_bounds hm i).1

private theorem integral_one_Ico {l r : ℝ} (hlr : l ≤ r) :
    (∫ _ : ℝ in Ico l r, (1 : ℝ)) = r - l := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr]
  simp

private theorem integral_one_div_mesh {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (∫ u in meshInterval m i, 1 / u) = logRatio m i :=
  integral_one_div_Ico (endpoint_pos hm i) (endpoint_bounds hm i).2.1.le

private theorem integral_one_mesh {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (∫ _ in meshInterval m i, (1 : ℝ)) = intervalWidth m i :=
  integral_one_Ico (endpoint_bounds hm i).2.1.le

private theorem vector_setIntegral (s : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) :
    (∫ x : Fin 2 → ℝ in (fun v : Fin 2 → ℝ => (v 0, v 1)) ⁻¹' s, F (x 0, x 1)) =
      ∫ p in s, F p := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have he : MeasurePreserving e := volume_preserving_piFinTwo _
  exact he.setIntegral_preimage_emb e.measurableEmbedding F s

private theorem integral_offDiagonal_separable {m : ℕ} {i j : Fin m} (hij : i < j)
    (f g : ℝ → ℝ) :
    (∫ x in cell m (i, j), f (x 0) * g (x 1)) =
      (∫ u in meshInterval m i, f u) * ∫ t in meshInterval m j, g t := by
  rw [cell_eq_rectangle_of_lt (p := (i, j)) hij]
  change (∫ x : Fin 2 → ℝ in (fun v : Fin 2 → ℝ => (v 0, v 1)) ⁻¹'
    (meshInterval m i ×ˢ meshInterval m j), f (x 0) * g (x 1)) = _
  rw [vector_setIntegral (meshInterval m i ×ˢ meshInterval m j)
    (fun p => f p.1 * g p.2), Measure.volume_eq_prod]
  exact setIntegral_prod_mul f g _ _

private theorem first_weight_eq {x : Fin 2 → ℝ} (hx : x 0 ≠ 0) :
    x 0 * (∏ k, 1 / x k) = 1 * (1 / x 1) := by
  rw [Fin.prod_univ_two, ← mul_assoc, mul_one_div_cancel hx]

private theorem second_weight_eq {x : Fin 2 → ℝ} (hx : x 1 ≠ 0) :
    x 1 * (∏ k, 1 / x k) = (1 / x 0) * 1 := by
  rw [Fin.prod_univ_two, mul_left_comm, mul_one_div_cancel hx]

theorem offDiagonal_mass {m : ℕ} (hm : 0 < m) {i j : Fin m} (hij : i < j) :
    (∫ x in cell m (i, j), ∏ k, 1 / x k) = logRatio m i * logRatio m j := by
  simp only [Fin.prod_univ_two]
  rw [integral_offDiagonal_separable hij, integral_one_div_mesh hm, integral_one_div_mesh hm]

theorem offDiagonal_first {m : ℕ} (hm : 0 < m) {i j : Fin m} (hij : i < j) :
    (∫ x in cell m (i, j), x 0 * ∏ k, 1 / x k) = intervalWidth m i * logRatio m j := by
  calc
    _ = ∫ x in cell m (i, j), (1 : ℝ) * (1 / x 1) := by
      apply setIntegral_congr_fun (measurableSet_cell m (i, j))
      intro x hx
      exact first_weight_eq ((endpoint_pos hm i).trans_le hx.1.1.1).ne'
    _ = _ := by
      rw [integral_offDiagonal_separable hij (fun _ => 1) (fun t => 1 / t),
        integral_one_mesh hm, integral_one_div_mesh hm]

theorem offDiagonal_second {m : ℕ} (hm : 0 < m) {i j : Fin m} (hij : i < j) :
    (∫ x in cell m (i, j), x 1 * ∏ k, 1 / x k) = logRatio m i * intervalWidth m j := by
  calc
    _ = ∫ x in cell m (i, j), (1 / x 0) * (1 : ℝ) := by
      apply setIntegral_congr_fun (measurableSet_cell m (i, j))
      intro x hx
      exact second_weight_eq ((endpoint_pos hm j).trans_le hx.1.2.1).ne'
    _ = _ := by
      rw [integral_offDiagonal_separable hij (fun u => 1 / u) (fun _ => 1),
        integral_one_div_mesh hm, integral_one_mesh hm]

private theorem integral_diagonal_separable {m : ℕ} (i : Fin m) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (endpoint m i.val) (endpoint m (i.val + 1))))
    (hg : ContinuousOn g (Icc (endpoint m i.val) (endpoint m (i.val + 1)))) :
    (∫ x in cell m (i, i), f (x 0) * g (x 1)) =
      ∫ u in meshInterval m i, f u * ∫ t in Ioo u (endpoint m (i.val + 1)), g t := by
  let l := endpoint m i.val
  let r := endpoint m (i.val + 1)
  let s := Ico l r ×ˢ Ico l r
  let o : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let F := fun p : ℝ × ℝ => f p.1 * g p.2
  have ho : MeasurableSet o := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hF : ContinuousOn F (Icc l r ×ˢ Icc l r) :=
    (hf.comp continuous_fst.continuousOn (fun _ hp => hp.1)).mul
      (hg.comp continuous_snd.continuousOn (fun _ hp => hp.2))
  have hInt : IntegrableOn F s (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
  have hIndicator : IntegrableOn (o.indicator F) (Ico l r ×ˢ Ico l r) (volume.prod volume) :=
    hInt.indicator ho
  change (∫ x : Fin 2 → ℝ in (fun v : Fin 2 → ℝ => (v 0, v 1)) ⁻¹' (s ∩ o),
    F (x 0, x 1)) = _
  rw [vector_setIntegral (s ∩ o) F, Measure.volume_eq_prod, ← setIntegral_indicator ho]
  change (∫ p in Ico l r ×ˢ Ico l r, o.indicator F p ∂volume.prod volume) = _
  rw [setIntegral_prod _ hIndicator]
  apply setIntegral_congr_fun measurableSet_Ico
  intro u hu
  have hfun : (fun t => o.indicator F (u, t)) =
      (Ioi u).indicator (fun t => f u * g t) := by
    funext t
    by_cases ht : u < t <;> simp [o, F, ht]
  change (∫ t in Ico l r, o.indicator F (u, t)) = f u * ∫ t in Ioo u r, g t
  rw [hfun, setIntegral_indicator measurableSet_Ioi]
  have hregion : Ico l r ∩ Ioi u = Ioo u r := by
    ext t
    constructor
    · intro ht
      exact ⟨ht.2, ht.1.2⟩
    · intro ht
      exact ⟨⟨hu.1.trans ht.1.le, ht.2⟩, ht.1⟩
  rw [hregion, integral_const_mul]

private theorem continuousOn_reciprocal {l r : ℝ} (hl : 0 < l) :
    ContinuousOn (fun u : ℝ => 1 / u) (Icc l r) :=
  continuousOn_const.div continuousOn_id (fun _ hu => (hl.trans_le hu.1).ne')

private theorem integral_diagonal_right_reciprocal {m : ℕ} (hm : 0 < m) (i : Fin m)
    {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (endpoint m i.val) (endpoint m (i.val + 1)))) :
    (∫ x in cell m (i, i), f (x 0) * (1 / x 1)) =
      ∫ u in meshInterval m i, f u * Real.log (endpoint m (i.val + 1) / u) := by
  rw [integral_diagonal_separable i hf (continuousOn_reciprocal (endpoint_pos hm i))]
  apply setIntegral_congr_fun measurableSet_Ico
  intro u hu
  change f u * (∫ t in Ioo u (endpoint m (i.val + 1)), 1 / t) =
    f u * Real.log (endpoint m (i.val + 1) / u)
  rw [← integral_Ico_eq_integral_Ioo]
  rw [integral_one_div_Ico ((endpoint_pos hm i).trans_le hu.1) hu.2.le]

private theorem integral_log_ratio_div_Ico {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    (∫ u in Ico l r, (1 / u) * Real.log (r / u)) = Real.log (r / l) ^ 2 / 2 := by
  have hr := hl.trans_le hlr
  have hpos (u : ℝ) (hu : u ∈ Icc l r) : 0 < u := hl.trans_le hu.1
  have hlog : ContinuousOn (fun u : ℝ => Real.log (r / u)) (Icc l r) :=
    (continuousOn_const.div continuousOn_id (fun u hu => (hpos u hu).ne')).log
      (fun u hu => (div_pos hr (hpos u hu)).ne')
  have hint : IntervalIntegrable (fun u : ℝ => (1 / u) * Real.log (r / u)) volume l r :=
    ((continuousOn_reciprocal hl).mul hlog).intervalIntegrable_of_Icc hlr
  have hd (u : ℝ) (hu : u ∈ uIcc l r) :
      HasDerivAt (fun t : ℝ => -(Real.log r - Real.log t) ^ 2 / 2)
        ((1 / u) * Real.log (r / u)) u := by
    have hu' : u ∈ Icc l r := by simpa only [uIcc_of_le hlr] using hu
    have hlogu := (Real.hasDerivAt_log (hpos u hu').ne').const_sub (Real.log r)
    have hderiv := ((hlogu.pow 2).neg).div_const (2 : ℝ)
    apply hderiv.congr_deriv
    rw [Real.log_div hr.ne' (hpos u hu').ne']
    norm_num [one_div]
    ring
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, Real.log_div hr.ne' hl.ne']
  simp
  ring

private theorem integral_log_ratio_Ico {l r : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    (∫ u in Ico l r, Real.log (r / u)) = (r - l) - l * Real.log (r / l) := by
  have hr := hl.trans_le hlr
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr]
  calc
    _ = ∫ u in l..r, Real.log r - Real.log u := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : u ∈ Icc l r := by simpa only [uIcc_of_le hlr] using hu
      exact Real.log_div hr.ne' (hl.trans_le hu'.1).ne'
    _ = _ := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
        intervalIntegral.integral_const, integral_log, Real.log_div hr.ne' hl.ne']
      simp only [smul_eq_mul]
      ring

theorem diagonal_mass {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (∫ x in cell m (i, i), ∏ k, 1 / x k) = logRatio m i ^ 2 / 2 := by
  simp only [Fin.prod_univ_two]
  rw [integral_diagonal_right_reciprocal hm i (continuousOn_reciprocal (endpoint_pos hm i))]
  exact integral_log_ratio_div_Ico (endpoint_pos hm i) (endpoint_bounds hm i).2.1.le

theorem diagonal_first {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (∫ x in cell m (i, i), x 0 * ∏ k, 1 / x k) =
      intervalWidth m i - endpoint m i.val * logRatio m i := by
  calc
    _ = ∫ x in cell m (i, i), (1 : ℝ) * (1 / x 1) := by
      apply setIntegral_congr_fun (measurableSet_cell m (i, i))
      intro x hx
      exact first_weight_eq ((endpoint_pos hm i).trans_le hx.1.1.1).ne'
    _ = _ := by
      rw [integral_diagonal_right_reciprocal hm i continuousOn_const]
      simp only [one_mul]
      exact integral_log_ratio_Ico (endpoint_pos hm i) (endpoint_bounds hm i).2.1.le

theorem diagonal_second {m : ℕ} (hm : 0 < m) (i : Fin m) :
    (∫ x in cell m (i, i), x 1 * ∏ k, 1 / x k) =
      endpoint m (i.val + 1) * logRatio m i - intervalWidth m i := by
  let l := endpoint m i.val
  let r := endpoint m (i.val + 1)
  have hl := endpoint_pos hm i
  have hlr := (endpoint_bounds hm i).2.1.le
  calc
    _ = ∫ x in cell m (i, i), (1 / x 0) * (1 : ℝ) := by
      apply setIntegral_congr_fun (measurableSet_cell m (i, i))
      intro x hx
      exact second_weight_eq (hl.trans_le hx.1.2.1).ne'
    _ = ∫ u in Ico l r, r * (1 / u) - 1 := by
      rw [integral_diagonal_separable i (continuousOn_reciprocal hl) continuousOn_const]
      apply setIntegral_congr_fun measurableSet_Ico
      intro u hu
      change (1 / u) * (∫ _ : ℝ in Ioo u r, (1 : ℝ)) = r * (1 / u) - 1
      rw [← integral_Ico_eq_integral_Ioo, integral_one_Ico hu.2.le]
      field_simp [(hl.trans_le hu.1).ne']
      rfl
    _ = _ := by
      rw [integral_sub ((integrableOn_one_div_Ico r hl).const_mul r) (integrable_const _),
        integral_const_mul, integral_one_div_Ico hl hlr, integral_one_Ico hlr]
      rfl

end
end ImbalancedChen.P5OriginalU5CellMoments
