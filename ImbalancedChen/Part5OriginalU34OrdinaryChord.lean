import ImbalancedChen.Part5OriginalU34H430Integrable
import ImbalancedChen.Part5OriginalU34H430AffinePrimitive
import ImbalancedChen.ActualThirdOriginalLocalCurvature
import Mathlib.Analysis.Convex.Deriv

/-! The ordinary upper chord in the author's U3/U4 numerical certificate.
Convexity is for the actual normalized upper sieve factor, not an
interpolated table. The entire s ≤ 3 strip uses the exact A(s)=1 formula. -/
namespace ImbalancedChen.Part5UpperTables.OriginalU34

noncomputable section
open Set MeasureTheory
open Part5OriginalUpsilon5CausalDictionary (a)
open OriginalU2CoupledRecurrenceSourceOnly

/-- The source upper factor is convex on the entire nonconstant
amplitude strip, from the two genuine coupled factors. -/
theorem convexOn_normalized_upper_sieve_factor :
    ConvexOn ℝ (Ici 3) upper := by
  have hc : ContinuousOn upper (Ici 3) := fun s hs =>
    (continuousAt_upper (by change 3 ≤ s at hs; linarith)).continuousWithinAt
  have hd : DifferentiableOn ℝ upper (interior (Ici 3)) := by
    rw [interior_Ici]
    exact fun s hs => (hasDerivAt_upper_tail hs).differentiableAt.differentiableWithinAt
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 3) hc hd ?_
  rw [interior_Ici]
  intro s hs t ht hst
  rw [(hasDerivAt_upper_tail hs).deriv, (hasDerivAt_upper_tail ht).deriv]
  change 3 < s at hs
  change 3 < t at ht
  have hlow := lower_monotone (show 2 ≤ s-1 by linarith)
    (show 2 ≤ t-1 by linarith) (sub_le_sub_right hst 1)
  have hup := upper_antitone (show 2 ≤ s by linarith) (show 2 ≤ t by linarith) hst
  have hn : lower (t-1)-upper t ≤ 0 := sub_nonpos.mpr
    ((lower_monotone (show 2 ≤ t-1 by linarith) (show 2 ≤ t by linarith)
      (by linarith)).trans (lower_le_upper (by linarith)))
  unfold upperSlope
  calc
    _ ≤ (lower (t-1)-upper t)/s :=
      div_le_div_of_nonneg_right (sub_le_sub hlow hup) (by linarith)
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by linarith : 0 < s) (by linarith : 0 < t)).mpr
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hst)]

/-- Directed endpoint estimates produce the ordinary upper chord. -/
theorem normalized_upper_sieve_chord {lo hi s fLo fHi : ℝ}
    (hlo : 3 ≤ lo) (hhi : lo < hi) (hs : s ∈ Icc lo hi)
    (hfl : upper lo ≤ fLo) (hfh : upper hi ≤ fHi) :
    upper s ≤ ((hi-s)*fLo+(s-lo)*fHi)/(hi-lo) := by
  let w := (s-lo)/(hi-lo)
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hhi.le)
  have hw' : 0 ≤ 1-w := sub_nonneg.mpr
    ((div_le_one (sub_pos.mpr hhi)).mpr (sub_le_sub_right hs.2 lo))
  have he : (1-w)*lo+w*hi=s := by
    dsimp [w]
    field_simp [sub_ne_zero.mpr hhi.ne']
    ring
  have h := convexOn_normalized_upper_sieve_factor.2 hlo (hlo.trans hhi.le)
    hw' hw (show (1-w)+w=1 by ring)
  simp only [smul_eq_mul,he] at h
  calc
    _ ≤ (1-w)*upper lo+w*upper hi := h
    _ ≤ (1-w)*fLo+w*fHi :=
      add_le_add (mul_le_mul_of_nonneg_left hfl hw') (mul_le_mul_of_nonneg_left hfh hw)
    _ = _ := by
      dsimp [w]
      field_simp [sub_ne_zero.mpr hhi.ne']
      ring

theorem upperAmplitude_eq_H (s : ℝ) : upperAmplitude s = H s := by
  unfold upperAmplitude H upper A
  ring

/-- Above the clamp, the manuscript's ordinary integrand is 4 Fbar(s)/(a t). -/
theorem ordinary_eq_normalized_upper {r : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hs : 2 ≤ r t/a) :
    upperAmplitude (rootArgument r t)*branchWeight r t =
      (4/a)*(upper (r t/a)/t) := by
  have ha : 0 < a := by norm_num [a]
  have hr : 0 < r t := by
    have h := (le_div_iff₀ ha).mp hs
    linarith
  rw [rootArgument,max_eq_right hs,upperAmplitude_eq_H,H,branchWeight]
  field_simp [ha.ne',hr.ne',ht.ne']

/-- For all actual root arguments below 3, including the clamped positive
width strip, the ordinary amplitude is exactly one. -/
theorem ordinary_eq_affine_weight_of_le_three {r : ℝ → ℝ} {t : ℝ}
    (hs : r t/a ≤ 3) :
    upperAmplitude (rootArgument r t)*branchWeight r t = branchWeight r t := by
  have h1 : 1 < rootArgument r t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h3 : rootArgument r t ≤ 3 := max_le (by norm_num) hs
  rw [upperAmplitude_eq_H, H_eq_one h1 h3, one_mul]

/-- Exact primitive used for the low-argument part of upper_piece. -/
theorem ordinary_affine_le_three_integral
    (α β l u : ℝ) (hα : 0 < α) (hl : 0 < l) (hlu : l ≤ u)
    (hRl : 0 < α+β*l) (hRu : 0 < α+β*u)
    (hs : ∀ t ∈ Icc l u, (α+β*t)/a ≤ 3) :
    (∫ t in l..u, upperAmplitude (rootArgument (fun t => α+β*t) t) *
      branchWeight (fun t => α+β*t) t) =
      (4/α)*Real.log (u*(α+β*l)/(l*(α+β*u))) := by
  calc
    _ = ∫ t in l..u, 4/((α+β*t)*t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hlu] at ht
      exact ordinary_eq_affine_weight_of_le_three (hs t ht)
    _ = _ := affine_weight_interval_integral_log_ratio hα hl hlu hRl hRu

/-- On a decreasing affine residual, the original endpoint chord is
integrated with exact logarithmic mass and first moment. Only the actual
endpoint upper bounds remain as finite numerical obligations. -/
theorem ordinary_affine_chord_integral_le
    (α β l u fLo fHi : ℝ) (hβ : β < 0) (hl : 0 < l) (hlu : l < u)
    (hs : 3 ≤ (α+β*u)/a)
    (hfl : upper ((α+β*u)/a) ≤ fLo)
    (hfh : upper ((α+β*l)/a) ≤ fHi) :
    (∫ t in l..u, upperAmplitude (rootArgument (fun t => α+β*t) t) *
      branchWeight (fun t => α+β*t) t) ≤
    (4/a)*((fLo*((u-l)-l*Real.log (u/l))+
      fHi*(u*Real.log (u/l)-(u-l)))/(u-l)) := by
  have ha : 0 < a := by norm_num [a]
  let s := fun t : ℝ => (α+β*t)/a
  have hAnti : StrictAnti s := by
    intro x y hxy
    apply (div_lt_div_iff_of_pos_right ha).mpr
    linarith only [mul_neg_of_neg_of_pos hβ (sub_pos.mpr hxy)]
  have hspan := hAnti hlu
  have hmem (t : ℝ) (ht : t ∈ Icc l u) : s t ∈ Icc (s u) (s l) :=
    ⟨hAnti.antitone ht.2,hAnti.antitone ht.1⟩
  let F := fun t : ℝ => upper (s t)/t
  let G := fun t : ℝ => ((fLo*(t-l)+fHi*(u-t))/(u-l))/t
  have hcontS : Continuous s := by unfold s; fun_prop
  have hcontF : ContinuousOn F (Icc l u) := by
    apply ContinuousOn.div
    · have hUpper : ContinuousOn upper (Ici (3:ℝ)) :=
        fun x hx => (continuousAt_upper (by change 3 ≤ x at hx; linarith)).continuousWithinAt
      exact hUpper.comp hcontS.continuousOn (fun t ht => hs.trans (hmem t ht).1)
    · exact continuousOn_id
    · intro t ht
      exact (hl.trans_le ht.1).ne'
  have hcontG : ContinuousOn G (Icc l u) := by
    apply ContinuousOn.div
    · fun_prop
    · exact continuousOn_id
    · intro t ht
      exact (hl.trans_le ht.1).ne'
  have hpoint (t : ℝ) (ht : t ∈ Icc l u) : F t ≤ G t := by
    apply div_le_div_of_nonneg_right _ (hl.trans_le ht.1).le
    have hs0 : 3 ≤ s u := hs
    have hfl' : upper (s u) ≤ fLo := hfl
    have hfh' : upper (s l) ≤ fHi := hfh
    have hc := normalized_upper_sieve_chord hs0 hspan (hmem t ht) hfl' hfh'
    apply hc.trans_eq
    let c : ℝ := -β/a
    have hc0 : 0 < c := div_pos (neg_pos.mpr hβ) ha
    have h1 : s l-s t = c*(t-l) := by dsimp [s,c]; ring
    have h2 : s t-s u = c*(u-t) := by dsimp [s,c]; ring
    have h3 : s l-s u = c*(u-l) := by dsimp [s,c]; ring
    rw [h1,h2,h3]
    field_simp [hc0.ne',sub_ne_zero.mpr hlu.ne']
  have hm := intervalIntegral.integral_mono_on hlu.le
    (hcontF.intervalIntegrable_of_Icc (μ := volume) hlu.le)
    (hcontG.intervalIntegrable_of_Icc (μ := volume) hlu.le) hpoint
  have hF : (∫ t in l..u, upperAmplitude (rootArgument (fun t => α+β*t) t) *
      branchWeight (fun t => α+β*t) t) = (4/a)*(∫ t in l..u,F t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hlu.le] at ht
    exact ordinary_eq_normalized_upper (hl.trans_le ht.1)
      ((by norm_num : (2:ℝ) ≤ 3).trans (hs.trans (hmem t ht).1))
  have hGi : (∫ t in l..u,G t) =
      (fLo*((u-l)-l*Real.log (u/l))+fHi*(u*Real.log (u/l)-(u-l)))/(u-l) := by
    have hpos : ∀ t ∈ Icc l u, t ≠ 0 := fun t ht => (hl.trans_le ht.1).ne'
    have hinv : IntervalIntegrable (fun t : ℝ => 1/t) volume l u :=
      (continuousOn_const.div continuousOn_id hpos).intervalIntegrable_of_Icc hlu.le
    have hlog : (∫ t in l..u, 1/t) = Real.log (u/l) :=
      integral_one_div_of_pos hl (hl.trans hlu)
    calc
      _ = ∫ t in l..u, (fLo-fHi)/(u-l) +
          ((fHi*u-fLo*l)/(u-l))*(1/t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hlu.le] at ht
        dsimp [G]
        field_simp [hpos t ht,hlu.ne']
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add continuousOn_const.intervalIntegrable (hinv.const_mul _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hlog]
        simp only [smul_eq_mul]
        ring
  rw [hF,← hGi]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end
end ImbalancedChen.Part5UpperTables.OriginalU34
