import ImbalancedChen.P3BM001ActualMean
import ImbalancedChen.Part3CommonSmoothCutoff
import ImbalancedChen.Part3GevreyCutoff
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCoprimeCount

/-!
# The scalar coprime error for the actual M-001 smoothing

The same fixed cutoff is sampled on the m carrier of S1, S2', and S3'.
The scalar main term uses its integral, with the actual first-moment
scale and the full modulus of the two coprime masks.
-/

namespace ImbalancedChen.Part3.M001

noncomputable section

open Finset MeasureTheory MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators SchwartzMap FourierTransform

private theorem fixedMeanCutoff_apply (t : ℝ) :
    GevreyCutoff.cutoffSchwartz t = (GevreyCutoff.cutoff t : ℂ) := rfl

private theorem fixedMeanCutoff_not_lt_zero {t : ℝ}
    (ht : GevreyCutoff.cutoff t ≠ 0) : 0 ≤ t := by
  have hs := (GevreyCutoff.cutoff_tsupport_subset (subset_closure ht)).1
  linarith

private theorem fixedMeanCutoff_zero_of_neg (t : ℝ) (ht : t < 0) :
    GevreyCutoff.cutoffSchwartz t = 0 := by
  rw [fixedMeanCutoff_apply, Complex.ofReal_eq_zero]
  by_contra h
  exact (not_le_of_gt ht) (fixedMeanCutoff_not_lt_zero h)

private theorem fixedMeanCutoff_mem_carrier {V : ℝ} (hV : 0 < V) (m : ℕ)
    (hm : GevreyCutoff.cutoffSchwartz ((m : ℝ) / V) ≠ 0) :
    m ∈ smoothMajorantCarrier V := by
  have hm' : GevreyCutoff.cutoff ((m : ℝ) / V) ≠ 0 := by
    simpa only [fixedMeanCutoff_apply, ne_eq, Complex.ofReal_eq_zero] using hm
  have hb := GevreyCutoff.cutoff_tsupport_subset (subset_closure hm')
  apply mem_Icc.mpr
  exact ⟨Nat.ceil_le.mpr (by linarith [(le_div_iff₀ hV).mp hb.1]),
    Nat.le_floor (by linarith [(div_le_iff₀ hV).mp hb.2])⟩

private theorem fixedMeanCutoff_fourier_zero :
    (𝓕 GevreyCutoff.cutoffSchwartz) 0 = ((∫ t : ℝ, GevreyCutoff.cutoff t) : ℂ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq]
  simp [fixedMeanCutoff_apply, integral_complex_ofReal]

private def fixedMeanDilated (t : ℝ) (ht : 0 < t) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearEquiv.smulOfNeZero ℝ ℝ t⁻¹ (inv_ne_zero ht.ne')).toContinuousLinearEquiv
    GevreyCutoff.cutoffSchwartz

private theorem fixedMeanDilated_apply (t : ℝ) (ht : 0 < t) (x : ℝ) :
    fixedMeanDilated t ht x = GevreyCutoff.cutoffSchwartz (x / t) := by
  change GevreyCutoff.cutoffSchwartz (t⁻¹ * x) = _
  rw [div_eq_mul_inv, mul_comm]

private theorem fixedMeanDilated_fourier (t : ℝ) (ht : 0 < t) (y : ℝ) :
    (𝓕 (fixedMeanDilated t ht)) y = t • (𝓕 GevreyCutoff.cutoffSchwartz) (t * y) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq,
    Real.fourier_real_eq]
  have hphase (x : ℝ) : x / t * (t * y) = x * y := by field_simp
  calc
    _ = ∫ x : ℝ, Real.fourierChar (-(x / t * (t * y))) •
        GevreyCutoff.cutoffSchwartz (x / t) := by
      simp only [hphase, fixedMeanDilated_apply]
    _ = |t| • ∫ x : ℝ, Real.fourierChar (-(x * (t * y))) •
        GevreyCutoff.cutoffSchwartz x :=
      MeasureTheory.Measure.integral_comp_div
        (fun x : ℝ => Real.fourierChar (-(x * (t * y))) • GevreyCutoff.cutoffSchwartz x) t
    _ = _ := by rw [abs_of_pos ht]

private theorem fixedMeanPoisson_zero_residue :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      ‖(∑' h : ℤ, GevreyCutoff.cutoffSchwartz ((h : ℝ) / t)) -
        t • (𝓕 GevreyCutoff.cutoffSchwartz) 0‖ ≤ C := by
  obtain ⟨C, hC, hdecay⟩ :=
    CommonSmoothCutoff.schwartz_norm_le_rapidDecay (𝓕 GevreyCutoff.cutoffSchwartz) 2
  refine ⟨2 * C, by positivity, fun t ht => ?_⟩
  let f (h : ℤ) : ℂ := t • (𝓕 GevreyCutoff.cutoffSchwartz) (t * (h : ℝ))
  let g : ℤ → ℂ := Function.update f 0 0
  have hphase (h : ℤ) : fourier h ((0 : ℝ) : UnitAddCircle) = 1 := by simp [fourier_apply]
  have hsum : (∑' h : ℤ, GevreyCutoff.cutoffSchwartz ((h : ℝ) / t)) = ∑' h : ℤ, f h := by
    simpa only [zero_add, fixedMeanDilated_apply, fixedMeanDilated_fourier,
      hphase, mul_one, f] using (fixedMeanDilated t ht).tsum_eq_tsum_fourier 0
  obtain ⟨hmajor, hmass⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h : ℤ) : ‖g h‖ ≤ C * poissonNonzeroDecay t h := by
    by_cases hh : h = 0
    · simp [g, poissonNonzeroDecay, hh]
    · simp only [g, f, Function.update_of_ne hh, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        poissonNonzeroDecay, if_neg hh]
      exact (mul_le_mul_of_nonneg_left (hdecay (t * (h : ℝ))) ht.le).trans_eq (by ring)
  have hnorm : Summable (fun h : ℤ => ‖g h‖) :=
    (hmajor.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  have hremove (h : ℤ) : (if h = 0 then 0 else f h) = g h := by
    by_cases hh : h = 0 <;> simp [g, hh]
  rw [hsum, Summable.tsum_eq_add_tsum_ite' (f := f) 0 hnorm.of_norm]
  simp only [hremove, f, Int.cast_zero, mul_zero, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hnorm).trans ?_
  calc
    _ ≤ ∑' h : ℤ, C * poissonNonzeroDecay t h :=
      hnorm.tsum_le_tsum hpoint (hmajor.mul_left C)
    _ = C * ∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
    _ ≤ _ := by simpa only [mul_comm 2 C] using mul_le_mul_of_nonneg_left hmass hC.le

private theorem fixedMean_multiples_eq_lattice {V : ℝ} (hV : 0 < V) {d : ℕ} (hd : 0 < d) :
    (∑ m ∈ smoothMajorantCarrier V, if d ∣ m then
      GevreyCutoff.cutoffSchwartz ((m : ℝ) / V) else 0) =
      ∑' z : ℤ, GevreyCutoff.cutoffSchwartz ((z : ℝ) / (V / d)) := by
  let f (m : ℕ) : ℂ := if d ∣ m then GevreyCutoff.cutoffSchwartz ((m : ℝ) / V) else 0
  let g (z : ℤ) : ℂ := GevreyCutoff.cutoffSchwartz ((z : ℝ) / (V / d))
  have hT : 0 < V / (d : ℝ) := div_pos hV (by exact_mod_cast hd)
  have hz (z : Function.support g) : 0 ≤ z.val := by
    have h : 0 ≤ (z.val : ℝ) / (V / d) :=
      le_of_not_gt fun hneg => z.property (fixedMeanCutoff_zero_of_neg _ hneg)
    have := (le_div_iff₀ hT).mp h
    simp only [zero_mul] at this
    exact_mod_cast this
  let i (z : Function.support g) : ℕ := d * z.val.toNat
  have hcast (z : Function.support g) : (z.val.toNat : ℤ) = z.val :=
    Int.toNat_of_nonneg (hz z)
  have hi : Function.Injective i := by
    intro z z' he
    have hnat : z.val.toNat = z'.val.toNat := Nat.eq_of_mul_eq_mul_left hd he
    apply Subtype.ext
    rw [← hcast z, ← hcast z', hnat]
  have hf : Function.support f ⊆ Set.range i := by
    intro m hm
    have hm' : d ∣ m ∧ GevreyCutoff.cutoffSchwartz ((m : ℝ) / V) ≠ 0 := by
      simpa only [f, Function.mem_support, ne_eq, ite_eq_right_iff,
        Classical.not_imp] using hm
    obtain ⟨n, rfl⟩ := hm'.1
    have hscale : (n : ℝ) / (V / (d : ℝ)) = ((d * n : ℕ) : ℝ) / V := by
      simp only [div_div_eq_mul_div, Nat.cast_mul, mul_comm]
    have hn : (n : ℤ) ∈ Function.support g := by
      simpa only [Function.mem_support, g, Int.cast_natCast, hscale] using hm'.2
    exact ⟨⟨n, hn⟩, by simp [i]⟩
  have hg (z : Function.support g) : f (i z) = g z := by
    have hnat : (z.val.toNat : ℝ) = (z.val : ℝ) := by exact_mod_cast hcast z
    simp only [i, f, g, dvd_mul_right, if_true, Nat.cast_mul, hnat, div_div_eq_mul_div]
    rw [mul_comm (d : ℝ)]
  change (∑ m ∈ smoothMajorantCarrier V, f m) = ∑' z : ℤ, g z
  calc
    _ = ∑' m : ℕ, f m := by
      symm
      apply tsum_eq_sum
      intro m hm
      have hz : GevreyCutoff.cutoffSchwartz ((m : ℝ) / V) = 0 := by
        by_contra h
        exact hm (fixedMeanCutoff_mem_carrier hV m h)
      simp only [f, hz, ite_self]
    _ = _ := tsum_eq_tsum_of_ne_zero_bij i hi hf hg

private theorem fixedMean_multiples_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ V : ℝ, 0 < V → ∀ d : ℕ, 0 < d →
      |(∑ m ∈ smoothMajorantCarrier V, if d ∣ m then
          GevreyCutoff.cutoff ((m : ℝ) / V) else 0) -
        (V / (d : ℝ)) * (∫ x : ℝ, GevreyCutoff.cutoff x)| ≤ C := by
  obtain ⟨C, hC, hp⟩ := fixedMeanPoisson_zero_residue
  refine ⟨C, hC, fun V hV d hd => ?_⟩
  have hw := hp (V / (d : ℝ)) (div_pos hV (by exact_mod_cast hd))
  rw [← fixedMean_multiples_eq_lattice hV hd, fixedMeanCutoff_fourier_zero] at hw
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_mul]
  simpa only [fixedMeanCutoff_apply, apply_ite Complex.ofReal,
    Complex.ofReal_zero, Complex.real_smul, integral_complex_ofReal] using hw

/-- The scalar remainder of the original S1 on its actual m carrier has
a universal divisor-count bound. The constant is independent of scale
and of the coprime modulus. -/
theorem fixedCutoff_meanCoprimeRemainder_abs_le :
    ∃ C : ℝ, 0 < C ∧ ∀ V : ℝ, 0 < V → ∀ N : ℕ, 0 < N →
      |meanCoprimeRemainder (smoothMajorantCarrier V)
        (fun m => GevreyCutoff.cutoff ((m : ℝ) / V))
        (V * ∫ t : ℝ, GevreyCutoff.cutoff t) N| ≤ C * (N.divisors.card : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := fixedMean_multiples_uniform
  refine ⟨C, hC, fun V hV N hN => ?_⟩
  unfold meanCoprimeRemainder
  calc
    _ = |∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) *
        ((∑ m ∈ smoothMajorantCarrier V, if d ∣ m then
          GevreyCutoff.cutoff ((m : ℝ) / V) else 0) -
          (V / (d : ℝ)) * (∫ x : ℝ, GevreyCutoff.cutoff x))| := by
      rw [coprime_weight_eq_moebius _ _ hN.ne', ← moebius_density hN.ne',
        mul_sum, ← sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro d _
      ring
    _ ≤ ∑ d ∈ N.divisors, |(ArithmeticFunction.moebius d : ℝ) *
        ((∑ m ∈ smoothMajorantCarrier V, if d ∣ m then
          GevreyCutoff.cutoff ((m : ℝ) / V) else 0) -
          (V / (d : ℝ)) * (∫ x : ℝ, GevreyCutoff.cutoff x))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ N.divisors, C := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa using mul_le_mul hmu (hbound V hV d (Nat.pos_of_mem_divisors hd))
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    _ = _ := by simp [mul_comm]

end
end ImbalancedChen.Part3.M001
