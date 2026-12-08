import ImbalancedChen.Part3ActualGeneralKRightEndpoint

/-!
The actual positive-axis K integral at imaginary order has positive real
part sufficiently far right. A fixed interval where the cosine is
positive gives a lower bound with a strictly slower exponential decay
than the possible negative contribution beyond that interval.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b

open ComplexOrderKBridgeSourceOnly ComplexOrderKRadialRegularitySourceOnly
open ComplexOrderKEntire20261025a _root_.RealOrderKExceptionalSourceOnly

/-- The literal imaginary-order K mode in native logarithmic coordinates. -/
def imaginaryK (tau r : ℝ) : ℂ := radialK ((tau : ℂ) * Complex.I) r

private theorem integrand_re (tau q t : ℝ) :
    (complexOrderIntegrand ((tau : ℂ) * Complex.I) q t).re =
      Real.exp (-q * Real.cosh t) * Real.cos (tau * t) := by
  have h : (tau : ℂ) * Complex.I * (t : ℂ) = ((tau * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [complexOrderIntegrand, h, Complex.cosh_mul_I, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re, zero_mul, sub_zero]

/-- Eventual positive real part of the literal integral as its argument grows. -/
theorem actual_imaginary_orderK_eventually_re_pos (tau : ℝ) :
    ∀ᶠ q : ℝ in atTop, 0 < (complexOrderK ((tau : ℂ) * Complex.I) q).re := by
  have hcos : ∀ᶠ t : ℝ in 𝓝 0, (1 / 2 : ℝ) < Real.cos (tau * t) := by
    have hc : ContinuousAt (fun t : ℝ => Real.cos (tau * t)) 0 := by fun_prop
    exact hc.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hcos
  let ε := δ / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hfirst {t : ℝ} (ht : 0 ≤ t) (hte : t ≤ ε) : (1 / 2 : ℝ) ≤ Real.cos (tau * t) := by
    have hb : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht]
      change t ≤ δ / 2 at hte
      linarith
    exact (show (1 / 2 : ℝ) < Real.cos (tau * t) from hball hb).le
  let E : ℝ → ℝ := fun t => Real.exp (-Real.cosh t)
  have hE : IntegrableOn E (Ioi (0 : ℝ)) := by
    have h := realOrderIntegrand_integrable 0 (by norm_num : (0 : ℝ) < 1)
    convert h using 1
    funext t
    simp [E, realOrderIntegrand]
  let C := ∫ t in Ioi ε, E t
  let c₀ := Real.cosh (ε / 2)
  let c₁ := Real.cosh ε
  have hc : 0 < c₁ - c₀ := by
    apply sub_pos.mpr (Real.cosh_lt_cosh.mpr ?_)
    rw [abs_of_pos hε, abs_of_pos (by positivity : 0 < ε / 2)]
    linarith
  have hlim : Tendsto (fun q : ℝ => (C * Real.exp c₁) * Real.exp (-(q * (c₁ - c₀))))
      atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const hc)
    simpa only [Function.comp_apply, id_eq, mul_zero] using tendsto_const_nhds.mul he
  have hsmall := hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hsmall] with q hq hsmallq
  let F : ℝ → ℝ := fun t => Real.exp (-q * Real.cosh t) * Real.cos (tau * t)
  have hcomplex : IntegrableOn (complexOrderIntegrand ((tau : ℂ) * Complex.I) q) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using
      complexOrderMoment_integrable 0 ((tau : ℂ) * Complex.I) (by linarith : 0 < q)
  have hF : IntegrableOn F (Ioi 0) :=
    hcomplex.re.congr (Eventually.of_forall (integrand_re tau q))
  have hleftF : IntegrableOn F (Ioc 0 ε) := hF.mono_set Ioc_subset_Ioi_self
  have htailF : IntegrableOn F (Ioi ε) := hF.mono_set (Ioi_subset_Ioi hε.le)
  have hleft : ε / 4 * Real.exp (-q * c₀) ≤ ∫ t in Ioc 0 ε, F t := by
    let lower := (1 / 2 : ℝ) * Real.exp (-q * c₀)
    have hfinite : IntegrableOn (fun _ : ℝ => lower) (Ioc 0 (ε / 2)) := by
      exact integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne
    have hle : ∀ t ∈ Ioc 0 (ε / 2), lower ≤ F t := by
      intro t ht
      have hcosht : Real.cosh t ≤ c₀ := Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg ht.1.le, abs_of_nonneg (by positivity : 0 ≤ ε / 2)]
        exact ht.2)
      have he : Real.exp (-q * c₀) ≤ Real.exp (-q * Real.cosh t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hcosht (by linarith))
      calc
        lower ≤ (1 / 2 : ℝ) * Real.exp (-q * Real.cosh t) :=
          mul_le_mul_of_nonneg_left he (by norm_num)
        _ ≤ F t := by
          change (1 / 2 : ℝ) * Real.exp (-q * Real.cosh t) ≤
            Real.exp (-q * Real.cosh t) * Real.cos (tau * t)
          rw [mul_comm (1 / 2 : ℝ)]
          exact mul_le_mul_of_nonneg_left (hfirst ht.1.le (by linarith [ht.2]))
            (Real.exp_pos _).le
    have hbound := setIntegral_mono_on hfinite (hF.mono_set Ioc_subset_Ioi_self)
      measurableSet_Ioc hle
    have hconst : (∫ _ in Ioc (0 : ℝ) (ε / 2), lower) =
        ε / 4 * Real.exp (-q * c₀) := by
      rw [integral_const]
      simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 2), smul_eq_mul, lower]
      ring
    rw [hconst] at hbound
    apply hbound.trans (setIntegral_mono_set hleftF ?_ ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (Real.exp_pos _).le (le_trans (by norm_num) (hfirst ht.1.le ht.2))
    · exact Eventually.of_forall (Ioc_subset_Ioc_right (by linarith : ε / 2 ≤ ε))
  have htail : -(C * Real.exp (-(q - 1) * c₁)) ≤ ∫ t in Ioi ε, F t := by
    let B := Real.exp (-(q - 1) * c₁)
    have htailE : IntegrableOn E (Ioi ε) := hE.mono_set (Ioi_subset_Ioi hε.le)
    have hbound := setIntegral_mono_on (htailE.const_mul (-B)) htailF
      measurableSet_Ioi (fun t ht => by
        have ht' : ε < t := ht
        have hcosht : c₁ ≤ Real.cosh t := Real.cosh_le_cosh.mpr (by
          rw [abs_of_pos hε, abs_of_pos (hε.trans ht')]
          exact ht'.le)
        have hdecay : Real.exp (-q * Real.cosh t) ≤ B * E t := by
          have hsplit : -q * Real.cosh t = -(q - 1) * Real.cosh t + -Real.cosh t := by ring
          rw [hsplit, Real.exp_add]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hcosht (by linarith)))
            (Real.exp_pos _).le
        calc
          -B * E t ≤ -(Real.exp (-q * Real.cosh t)) := by linarith only [hdecay]
          _ ≤ F t := by simpa only [neg_one_mul, mul_comm, F] using
            mul_le_mul_of_nonneg_right (Real.neg_one_le_cos (tau * t)) (Real.exp_pos _).le)
    rw [integral_const_mul] at hbound
    change -B * C ≤ _ at hbound
    rw [neg_mul, mul_comm B C] at hbound
    exact hbound
  have hstrict : C * Real.exp (-(q - 1) * c₁) < ε / 4 * Real.exp (-q * c₀) := by
    have h := mul_lt_mul_of_pos_right hsmallq (Real.exp_pos (-q * c₀))
    have he : Real.exp (-(q - 1) * c₁) =
        Real.exp c₁ * Real.exp (-(q * (c₁ - c₀))) * Real.exp (-q * c₀) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    simpa only [he, mul_assoc] using h
  have hsum : ∫ t in Ioi 0, F t > 0 := by
    rw [← Ioc_union_Ioi_eq_Ioi hε.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hleftF htailF]
    linarith only [hleft, htail, hstrict]
  change 0 < RCLike.re (∫ t in Ioi (0 : ℝ), complexOrderIntegrand ((tau : ℂ) * Complex.I) q t)
  rw [← integral_re hcomplex]
  change 0 < ∫ t in Ioi (0 : ℝ), (complexOrderIntegrand ((tau : ℂ) * Complex.I) q t).re
  simpa only [integrand_re, F] using hsum

/-- The actual reference mode is nonzero sufficiently far along the native tail. -/
theorem imaginaryK_eventually_ne_zero (tau : ℝ) :
    ∀ᶠ r : ℝ in atTop, imaginaryK tau r ≠ 0 := by
  filter_upwards [Real.tendsto_exp_atTop.eventually
    (actual_imaginary_orderK_eventually_re_pos tau)] with r hr
  intro hz
  change 0 < (imaginaryK tau r).re at hr
  simp [hz] at hr

/-- A nonzero reference value lies inside every prescribed native tail. -/
theorem imaginaryK_nonzero_anchor (tau R : ℝ) :
    ∃ a : ℝ, R < a ∧ imaginaryK tau a ≠ 0 :=
  ((eventually_gt_atTop R).and (imaginaryK_eventually_ne_zero tau)).exists

end ImbalancedChen.Part3.ImaginaryRadialCanonicalKSelection20261026b
